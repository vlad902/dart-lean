# site

A static front end for dart-lean's `closure.json`, deployed to GitHub Pages by CI
(`.github/workflows/lean_action_ci.yml`).

## Regenerate the data and serve locally

```sh
lake exe export_results --closure > closure.json
python3 scripts/build_site_data.py    # reads closure.json and the dart_data submodule, writes site/data.json
python3 -m http.server 8000 --directory site
```

Then open <http://localhost:8000/>.

`scripts/build_site_data.py` flags: `--closure`, `--dart-data`, `--repo` (the dart-lean checkout
whose `HEAD` commit/date go into the GitHub source links), `--out`.

DaRT's ring/property names, citations and recorded values (used to mark cells that are formalized
but not recorded in DaRT) come from the `dart_data` submodule, so the comparison is pinned to its
commit. Bump it with `git submodule update --remote dart_data` and commit.

## Files

- `scripts/build_site_data.py`: converts `closure.json` and the DaRT YAML into `site/data.json`
  (format in its docstring; `data.json` is generated, not checked in)
- `closure.json`: CI copies the raw `lake exe export_results --closure` output here so it is
  published next to the site (not checked in)
- `index.html`, `app.js`, `style.css`: a single-page app. The page is the query string,
  (`?rings`, `?ring/<n>`, `?properties`, `?property/<n>`, `?theorems`); view options are
  the fragment (`?ring/6#show=undecided`, `?theorems#prop=84`), as are the pages for why
  the closure decides a cell (`#why/<ring>/<cell>`, e.g. `#why/6/P_84/left`).
