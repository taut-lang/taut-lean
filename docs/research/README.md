# Taut 自动形式化与 Lean 兼容性调研

2026-12-17 · 技术调研与实验记录

这组调研讨论三个问题。用纯 Taut 实现 Lean 需要通过哪些兼容测试？哪些形式化工具可以补强系统软件验证？怎样让开发者少写重复检查，同时保留表达业务意图所需的语法？

| 阅读入口 | 重点 | 本地阅读版 |
|---|---|---|
| [Taut 的形式化能力上限与 Lean 兼容路线](taut-formal-horizon-2026-12-17/README.md) | 从证明内核到源码兼容与自举的分级验收、可复用的形式化能力库、Keel SharedRing 验证路径 | [HTML](taut-formal-horizon-2026-12-17/index.html#route) |
| [形式化语言与工具全景](taut-formal-horizon-2026-12-17/landscape.md) | 对照 Taut 既有研究和 S1–S7，评估规格审计、自动证明、并发、模型检查与编译正确性 | [HTML](taut-formal-horizon-2026-12-17/index.html#tools) |
| [Taut 现有语法能否支撑自动形式化](taut-syntax-2026-12-17/README.md) | 从九个仓库的真实写法、等价重构和失败样例评估语法取舍与推断缺口 | [HTML](taut-syntax-2026-12-17/index.html) |

## 如何解读实验

- **Lean 兼容基线**采用 Taut `ae0f917e`、Keel `efdc985a` 和 Lean 4.36.0。已有 Lean 工具对三组共 701 个根定理做了重放。它们可用作 `taut-lean` 的验收样本，尚不能据此判定新内核的兼容程度。可查看 [CoreTautSoundness](taut-formal-horizon-2026-12-17/evidence/core.json)、[TautKernelMetatheory](taut-formal-horizon-2026-12-17/evidence/kernel.json) 和 [KeelMetatheory](taut-formal-horizon-2026-12-17/evidence/keel.json) 的记录。
- **跨工具一致性**可从[选举模型对照实验](taut-formal-horizon-2026-12-17/landscape.md#model-export)读起。修改一处守卫后，内置模型检查的结论改变，导出的 TLA+ 和 Quint 文件却保持相同。该例展示了为什么需要独立检查翻译是否保留了原程序的行为。
- **语法与编程体验**采用较晚的 Taut `9cb2171c`，统计了 1,033 个文件、19,220 个函数或方法，并对照了 [66 个语法样例](taut-syntax-2026-12-17/evidence/logs/results.json)和 [22 组 Lean 导出](taut-syntax-2026-12-17/evidence/lean/summary.tsv)。其中包括预期被拒绝的负例。有关学习成本的判断仍需开发者使用测试。

## 阅读与复现

在仓库网页上可直接阅读 Markdown。下载后可用浏览器打开各目录的 `index.html`。跨仓源码引用固定到调研时的提交，查看受限仓库需要相应读取权限。后续实现可能已发生变化。

两份报告的复现命令分别位于[兼容路线附录](taut-formal-horizon-2026-12-17/README.md)和[语法报告第 7 节](taut-syntax-2026-12-17/README.md)末尾。请在对应报告目录内执行。示例中的 `../../../..` 指向同时包含 `taut-lean/`、`taut/`、`keel/` 等仓库的工作区。若本地目录不同，请将该参数替换为实际工作区路径。语法实验所需的九个提交见[快照清单](taut-syntax-2026-12-17/evidence/snapshots.txt)。

每轮调研的 `evidence/` 都保留了脚本、样例和结果。为隔离负例与未完成证明，Taut 和 Lean 样例以 `.taut.txt` 和 `.lean.txt` 保存，复现脚本在临时目录恢复或生成源码。日志中的本机工作区和临时目录前缀已替换为占位符。

在本索引所在目录执行以下命令，可校验两轮调研的归档文件。

```bash
(cd taut-formal-horizon-2026-12-17 && shasum -a 256 -c SHA256SUMS)
(cd taut-syntax-2026-12-17 && shasum -a 256 -c SHA256SUMS)
```
