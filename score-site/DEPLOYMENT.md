# Website deployment / 网站发布

The score archive is generated from `score-site/ratings/*.jsonl` and the subject manifest with `python3 score-site/build.py --repo . --out _site --snapshot $(git rev-parse HEAD)`. All source proofs and rating data belong on `main`; `gh-pages` contains only generated static output, including the original public proof files. Pages uses the root of `gh-pages` while GitHub's custom Actions runner is delayed. Rebuild and update this deployment branch when new ratings are added. Do not merge the generated branch back into main. The manual `score-pages.yml` workflow is available as an alternate deployment method only when the Pages source is set to GitHub Actions.

评分研究源文件均在 `main`；`gh-pages` 是预生成静态网站，不是独立研究分支。更新评级后运行上述构建并更新发布分支，不将生成分支反向合并到主库。GitHub 自定义 Actions 恢复时可通过设置切回该模式及手动工作流。
