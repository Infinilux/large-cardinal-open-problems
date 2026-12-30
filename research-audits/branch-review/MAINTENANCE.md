# 分支与目录维护

[首页](../../README.md) · [核验记录](README.md) · [分类清单](../TopicBranchManifest.json)

| 分支 | 用途 | 维护方式 |
|---|---|---|
| `main` | 研究文件、预印本、完整 Lean 工程和核验记录 | 以此为完整正本，保留原路径和归属。 |
| `formalize/preprint-theorem` | 待核验的改动 | 有新工作时允许暂时领先。集成前核对双方独有提交，发布时快进到包含双方成果的提交。 |
| `topics/*` | 九个领域的阅读副本 | 每个分支沿自己的历史前进。只从完整正本生成，禁止将筛选后的树反向合入完整分支。 |

## 改动一个主题

1. 在完整分支修改研究文件。在 [subjects.tsv](subjects.tsv) 给新增目录或独立稿填写一个主领域。独立综合台账用 `ledger`。每个路径以二级目录或二级文件为单位。
2. 如有交叉，在 [crosswalk.tsv](crosswalk.tsv) 填入相同主类、其他领域和理由。按问题的主要结论选主类。其他领域只列链接。修改主类时保留原领域作为交叉入口。
3. 对需要逐题核对的成果，更新 [focus.tsv](focus.tsv)。同一目录里的分问和不同 Lean 工程可以分列。普通入口相对于题目目录，`R:` 相对于 `research-audits/`，`C:` 指向公共工程中的模块与定理。新工程的定理名可登记在 [review.py](review.py) 的 `local_declarations` 中。
4. 提交研究文件，确定包含全部研究改动的来源提交。后面的清单、导航和快照可以放在独立的提交中。这样能从领域分支追溯到确切的研究文件版本。

## 比较与重建

使用完整 Git 历史和 Python 3.10 以上版本。在仓库根目录先读取远端分支。以下检查不会改写分支。

~~~sh
git fetch origin
python -B research-audits/branch-review/review.py ../branch-live --current
python -B research-audits/branch-review/mirrors.py --check
~~~

`--check` 验证来源、九个领域分支及生成的页面。如果主库有新研究文件，先核对差异。确认完整分支的 HEAD 是新的研究来源后，生成目录和候选提交。

~~~sh
python -B research-audits/branch-review/mirrors.py --source HEAD --write-index
python -B research-audits/branch-review/mirrors.py --prepare ../topic-plan.json
git diff --check
~~~

- `--write-index` 根据主类表生成清单、逐题说明和九份领域目录。同步修订首页的条目数和核验记录。
- `--prepare` 使用清单中固定的来源，读取每个领域分支当前的远端引用作为父提交。它检查历史文件和归属、复用来源子树、生成领域首页并复核结果。输出文件必须是新路径。未改动的领域保留原来源和分支端点。命令只写本地 Git 对象与计划文件，不移动引用，也不推送。
- 计划包含 `source`、`parents` 和 `topics`。对照 `git diff --stat` 及 `git merge-base --is-ancestor` 检查旧分支与各候选提交。若远端发生变化，先取回并审核新增工作，重新生成计划。保留独立修改和所有历史，禁止强推。

## 发布与复核

提交页面后，用该完整提交的 ID 作为 [snapshot.json](snapshot.json) 中两个完整分支的值，填入计划中的九个领域提交。快照记录文件本身可以在下一个提交中更新。复查 [check_snapshot.py](check_snapshot.py) 的固定计数和定理入口，按实际变更更新断言，再运行脚本。

推送时采用一次原子快进更新，使完整分支与九个领域分支同时生效。用 `git ls-remote --heads origin` 比对实际端点，取回引用后重跑 `mirrors.py --check` 与 `review.py ../branch-live --current`。工作区有变动时，先检查这些变化，不用覆盖式同步。

历史版本可从 [整理前的比较](https://github.com/Infinilux/xiaoti-kuangzuo/blob/a53aa1a168f93aff5c80e0690be6b599573fb044/research-audits/branch-review/README.md) 及各分支的提交记录追溯。
