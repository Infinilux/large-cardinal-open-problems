# 小题狂做 · 网站构建与发布

[线上索引](https://infinilux.github.io/xiaoti-kuangzuo/) · [评分规则 v1.3](RUBRIC.md) · [定理参照](ANCHOR-SOURCES.md) · [历史试评](CALIBRATION.md)

## 数据来源

- 专题来自 `research-audits/TopicBranchManifest.json`，按目录分组。主领域按原记录的结论归属筛选。筛选后的专题与图表计数分别保留另一个筛选条件，方便比较或换档。
- 原始档案位于 `score-site/ratings/*.jsonl`。成果分按 K、A、I、D、T 用十进制计算。仅有区间时不分配名次，也不取中点。挂起的成果分不参与排名或优先线统计。
- `difficulty.tsv` 是单独的 AI 阅读难度暂估。等级只描述读懂所列论证需要的背景与技术。1 为基本定义和直接计算，2 为课程内常规工具，3 为专业背景和多引理组合，4 为研究文献中的专门技术，5 为多种高阶技术的联用。各级说明见 `web/explore.js`。先案、重复或关联入口、未解决和材料不足的记录留空。
- 暂估按记录 ID 关联。更新时审阅题名、假设、证明摘要和结论后填入 1–5，并更新第三列。该列是 `build.py` 中 `basis(row)` 的结果，依次取中文题名、假设、证明摘要、结论及状态，以 ASCII 31 分隔，计算 UTF-8 内容的 SHA-256，取前 12 位十六进制。任何一项变动都会使旧暂估失效，直至复核。
- 定理的示例分项及原有试评在 `web/calibration.js`，中英文证据与定理链接在 `web/evidence.js`。它们不回写原始评分。只有点值与原分项仍匹配的历史试评才并列展示。
- 发布构建仅复制当前仓库中受 Git 跟踪且符合格式要求的稿件。页面可按需读取站内原稿，仓库链接指向构建时的提交。

## 构建与检查

从仓库根目录运行。构建使用 Python 3.10+ 标准库。单元测试和审计使用 Node.js 18+，无需安装前端依赖。请使用一个独立的空输出目录以免混入旧稿件。

```sh
python score-site/test-build.py
node score-site/test-calibration.cjs
python score-site/build.py --repo . --out _site
node score-site/test-explore.cjs _site/score-data.json
node score-site/audit.cjs
node score-site/audit.cjs _site/score-data.json
python -m http.server 8741 --bind 127.0.0.1 --directory _site
```

提交快照默认取当前 HEAD，也可用 `--snapshot <commit>` 指定来源。浏览器通过 HTTP 读取 JSON 和稿件。用另一终端运行可选的浏览器回归测试，需已安装 Python Playwright 与对应浏览器。最后的参数也可换成 `msedge`、`firefox` 或 `webkit`。

```sh
python score-site/test-browser.py http://127.0.0.1:8741/ chromium
```

## 发布

源码、评分和数学稿件在 `main`。GitHub Pages 读取 `gh-pages` 的根目录。先提交源码并从该提交生成静态文件，检查无效记录、重复 ID、快照、稿件清单和评分统计，再把构建结果（含 `.nojekyll`）更新到独立发布分支。不要将生成分支合回主库。构建器按脚本、样式、图标和预加载数据的实际内容生成缓存版本号。

The source archive lives on `main`. Publish the generated static site at the root of `gh-pages`, keeping the branches separate. The manual `score-pages.yml` workflow is an alternative only when the repository’s Pages source is set to GitHub Actions.
