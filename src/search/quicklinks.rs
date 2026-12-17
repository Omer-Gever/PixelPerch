//! Parameterized quicklinks for Search (`<keyword> <query>`).
//!
//! Pure URL-template matching and validation: never performs network requests
//! while typing; a matched URL is only opened when the user explicitly triggers
//! the result row.

use serde::Deserialize;

use crate::net::url_encode;

/// One user-configurable or built-in search keyword prefix.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuicklinkCfg {
    pub keyword: String,
    pub name: String,
    pub url: String,
}

/// Built-in HTTPS quicklinks shipped by default; users may override or clear
/// them with `quicklinks = []` under `[search]` in `config.toml`.
pub fn default_quicklinks() -> Vec<QuicklinkCfg> {
    vec![
        QuicklinkCfg {
            keyword: "gh".into(),
            name: "GitHub".into(),
            url: "https://github.com/search?q={q}".into(),
        },
        QuicklinkCfg {
            keyword: "yt".into(),
            name: "YouTube".into(),
            url: "https://www.youtube.com/results?search_query={q}".into(),
        },
        QuicklinkCfg {
            keyword: "w".into(),
            name: "Wikipedia".into(),
            url: "https://en.wikipedia.org/w/index.php?search={q}".into(),
        },
    ]
}

/// Accepts only strict `https://` URL templates with a non-empty valid host
/// and no control characters or whitespace.
pub fn validate_template(url: &str) -> bool {
    let Some(rest) = url.strip_prefix("https://") else {
        return false;
    };
    if url.chars().any(|c| c.is_control() || c.is_whitespace()) {
        return false;
    }
    let host = rest.split(['/', '?', '#']).next().unwrap_or("");
    if host.is_empty() || host.starts_with('.') || host.ends_with('.') || host.starts_with(':') || host.contains("..") || host.contains('@') {
        return false;
    }
    host.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b':'))
}

/// Matches an exact `<keyword> <non-empty-arg>` prefix (case-insensitive
/// keyword, whitespace separator required) against `links`, returning the
/// matched quicklink, raw trimmed argument, and expanded HTTPS URL.
pub fn match_quicklink<'a>(query: &str, links: &'a [QuicklinkCfg]) -> Option<(&'a QuicklinkCfg, String, String)> {
    let trimmed = query.trim();
    let (kw, rest) = trimmed.split_once(char::is_whitespace)?;
    let arg = rest.trim();
    if kw.is_empty() || arg.is_empty() {
        return None;
    }
    let link = links.iter().find(|l| {
        let key = l.keyword.trim();
        !key.is_empty() && key.eq_ignore_ascii_case(kw) && validate_template(&l.url)
    })?;
    let encoded = url_encode(arg);
    let url = if link.url.contains("{q}") {
        link.url.replace("{q}", &encoded)
    } else {
        link.url.clone()
    };
    Some((link, arg.to_string(), url))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_strict_https_templates_only() {
        assert!(validate_template("https://github.com/search?q={q}"));
        assert!(validate_template("https://en.wikipedia.org/w/index.php?search={q}"));
        assert!(validate_template("https://docs.rs/releases"));

        assert!(!validate_template("http://github.com/search?q={q}"));
        assert!(!validate_template("file:///C:/Windows/System32/cmd.exe"));
        assert!(!validate_template("javascript:alert(1)"));
        assert!(!validate_template("https://"));
        assert!(!validate_template("https:///search?q={q}"));
        assert!(!validate_template("https://user@github.com/search?q={q}"));
        assert!(!validate_template("https://github.com/search?q={q}\n"));
        assert!(!validate_template("https://github.com/search?q= {q}"));
        assert!(!validate_template("https://:443/search?q={q}"));
        assert!(!validate_template("https://a..b/search?q={q}"));
    }

    #[test]
    fn matches_exact_keyword_prefix_with_non_empty_arg() {
        let links = default_quicklinks();
        let (ql, arg, url) = match_quicklink("gh tokio", &links).expect("match");
        assert_eq!(ql.name, "GitHub");
        assert_eq!(arg, "tokio");
        assert_eq!(url, "https://github.com/search?q=tokio");

        // Case-insensitive keyword and extra surrounding whitespace.
        let (ql, arg, url) = match_quicklink("  YT   rust async  ", &links).expect("match");
        assert_eq!(ql.name, "YouTube");
        assert_eq!(arg, "rust async");
        assert_eq!(url, "https://www.youtube.com/results?search_query=rust%20async");
    }

    #[test]
    fn ignores_empty_arg_and_unknown_prefixes() {
        let links = default_quicklinks();
        assert_eq!(match_quicklink("gh", &links), None);
        assert_eq!(match_quicklink("gh   ", &links), None);
        assert_eq!(match_quicklink("ghost rider", &links), None);
        assert_eq!(match_quicklink("unknown query", &links), None);
        assert_eq!(match_quicklink("gh tokio", &[]), None);
    }

    #[test]
    fn percent_encodes_unicode_turkish_and_special_query_chars() {
        let links = default_quicklinks();
        let (_, _, url) = match_quicklink("w ışık & gölge? #1", &links).expect("match");
        assert_eq!(
            url,
            "https://en.wikipedia.org/w/index.php?search=%C4%B1%C5%9F%C4%B1k%20%26%20g%C3%B6lge%3F%20%231"
        );
    }

    #[test]
    fn skips_invalid_non_https_templates_in_config() {
        let links = vec![
            QuicklinkCfg { keyword: "bad".into(), name: "Bad".into(), url: "javascript:alert({q})".into() },
            QuicklinkCfg { keyword: "plain".into(), name: "Plain".into(), url: "http://example.com/?q={q}".into() },
            QuicklinkCfg { keyword: "ok".into(), name: "Docs".into(), url: "https://docs.rs/releases/search?query={q}".into() },
        ];
        assert_eq!(match_quicklink("bad test", &links), None);
        assert_eq!(match_quicklink("plain test", &links), None);
        let (ql, arg, url) = match_quicklink("ok serde", &links).expect("match");
        assert_eq!(ql.name, "Docs");
        assert_eq!(arg, "serde");
        assert_eq!(url, "https://docs.rs/releases/search?query=serde");
    }
}
