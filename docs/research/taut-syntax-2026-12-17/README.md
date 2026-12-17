# Taut 现有语法能否支撑自动形式化

2026-12-17 · Taut `9cb2171c` · [关联研究](../taut-formal-horizon-2026-12-17/README.md) · [原始样本与版本](evidence/snapshots.txt)

**建议维持当前 35 个硬关键字，保留现有核心表达方式。近期不安排以减少语法数量为目标的收敛。** 当前系统编程与自动验证路线的大多数例子都能直接写下意图。更迫切的问题是，用户提取一个普通函数、给集合追加元素或把循环交给编译器推断，能否持续得到同等级的验证结果。

对这份评估，“够用”有三种含义。

| 目标 | 判断 | 还差什么 |
|---|---|---|
| 用 Taut 编写经过验证的普通程序、系统组件和状态机 | 核心表达手段够用。现有表面支持精化、契约、状态、资源、模式、泛型、高阶回调及隔离证明 | 组合推断、入口状态快照、错误诊断、证据重放和业务法则复用 |
| 用纯 Taut 实现 Lean 及其他验证引擎 | 没发现必须先新增硬关键字的理由。现有记录、枚举、递归表示、集合和模块能承载内核及前端的数据结构 | 大规模实现、正确性、性能及生态兼容仍需实际验收。能实现一门语言与能在宿主语法中直接写出其全部定理是不同承诺 |
| 在普通 `.taut` 中原生书写全部 Lean、Iris、时序逻辑等构造 | 当前不能作此承诺。把全部机制设为日常语言要求会显著增加学习负担 | 保留版本化 Lean 源码入口和隔离的专家证明环境。先用库补领域表达，确有绑定、资源或效果规则缺口时才研究局部扩展 |

**最重要的产品原则是把“必须选择的业务语义”和“机器可以推导的事实”分开。** 溢出时回绕还是报错、错误时恢复还是保留部分状态、票据是否允许放弃，用户必须能明确表达。边界已经检查过、未写字段保持不变、简单循环的归纳事实、需要展开哪个辅助函数，应尽量由工具承担。

## 1. 现有语言表面与使用分布

[词法器](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/crates/taut-syntax/src/lexer.rs#L908)和[语法清单](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/crates/taut-syntax/src/lang_inventory.rs#L134)列出 35 个硬关键字。清单另有 22 个上下文词、2 个用于幽灵代码高亮的词。还有属性、点式操作、模式以及标准库约定。它们的学习成本与是否被词法器保留没有直接对应关系。

[现行决策 D-01 和 D-02](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/docs/DECISIONS.md#L10)支持限制硬关键字和减少无意义的同义表达。[D-54 至 D-65](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/docs/DECISIONS.md#L655)及 [D-76](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/docs/DECISIONS.md#L838)也明确保留了不同层次的表达方式。早期 [ADR-0006](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/docs/adr/0006-syntax-convergence.md)记录过移除一些形式的历史。若与后续决策、解析器及实测冲突，本文采用固定版本的实际行为。

### 在 9 个仓库中实测

用编译器自己的 `parse_with_file_id` 和 `AstVisitor` 读取 1,033 个文件，全部解析成功，共 19,220 个顶层函数或实现方法。Taut 自仓的标准库、包和应用单列，其他八仓合计 11,283 个函数。下表按**源码声明**计数。

| 仓库 | 函数与方法 | 带 `ensures` | 有 `inout` | 同时有 `inout` 和 `ensures` | 精化名义类型 | 线性记录 |
|---|---:|---:|---:|---:|---:|---:|
| Keel | 722 | 162 | 2 | 0 | 20 | 0 |
| Kova | 2,668 | 404 | 637 | 1 | 10 | 6 |
| Gantry | 2,081 | 100 | 441 | 0 | 24 | 0 |
| Carve | 1,401 | 67 | 613 | 0 | 17 | 0 |
| Pivot | 1,726 | 74 | 225 | 0 | 21 | 2 |
| WasmVM | 1,300 | 100 | 439 | 0 | 7 | 6 |
| P9IR | 605 | 42 | 329 | 0 | 38 | 0 |
| taut-kit | 780 | 37 | 143 | 1 | 7 | 0 |
| **八仓小计** | **11,283** | **978** | **2,829** | **2** | **135** | **14** |
| Taut 自仓 | 7,937 | 866 | 1,177 | 18 | 117 | 27 |

- 八仓 2,829 个带 `inout` 的函数中，404 个有多个 `inout` 参数。只有 [Kova 的 add_eh_type_sym](https://github.com/taut-lang/kova/blob/8a5ff0d2618a1023035572d0f1ed74321c2f485d/ir/module.taut#L189) 和 [taut-kit 的 add_file](https://github.com/taut-lang/taut-kit/blob/8b9a97a60faf4695c22ec7aa4b27072145d9b23c/diag/source_map.taut#L288) 同时写有 `ensures`，均仅约束返回值。八仓没有解析到 `old` 表达式。Taut 自仓则有 6 个使用 `old` 的函数，例如 [FixedVec.set](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/std/collections/fixed_vec.taut#L146)。3A.3 的单参数顺序状态切片值得优先做，但它只覆盖部分参数形态，单参数也可能是共享资源。
- 八仓中有 6,503 个带 `pub` 标记的函数，其中 927 个有 `ensures`。应优先对公共 API 做契约候选与调用方需求提示。函数没有显式后置条件不能推出它没有类型、状态机或其他保证。
- 八仓 9,052 个 `while` 中有 84 个写了循环不变量，其中 Keel 占 65 个。Keel 自身是 65/188。不能用其他项目很少写循环不变量来主张删掉该语法，也不能把没写注解计为自动证明了完整功能。
- 八仓中只有一个函数出现了本次统计的专家结构，见 [Pivot 的量词不变量](https://github.com/taut-lang/pivot/blob/8da218623c8608b794c78aed99102ca9565e60ba/abi/core.taut#L374)。这些结构包括显式量词、幽灵函数或块、策略块和带局部证明块的断言。Taut 自仓有 125 个这样的函数。专家机制集中在库中是合理的分布，单靠频次无法区分“库已封装”和“能力尚未被采用”。

[统计汇总](evidence/summary.csv) · [详细计数](evidence/counts.json) · [逐声明数据](evidence/ast.tsv) · [扫描脚本](evidence/census.sh)。取 Git 快照，不展开宏，不执行目标配置裁剪，跳过指定测试、示例等路径和 `is_test` 声明。保留工具、协议模型、平台变体及部分基准类应用。未计入单独的 trait 签名、外部声明及生成函数。本次范围与前次 9,622 个函数口径不同，不能计算增长率。没有开展开发者认知实验。

## 2. 必须保留的语法及其分工

| 语法组 | 应保留的理由 | 默认让用户怎么选 |
|---|---|---|
| `type`、`alias`、参数 `where`、`requires` | 分别表达身份隔离、共享表示的透明约束、局部单值限制和调用关系 | 业务 ID 用 `type`。既有值域要跨函数复用且允许混用时选 `alias`。只约束一个参数时就近写，依赖其他参数或状态时用 `requires` |
| `record … where`、`ensures`、`old` | 持续成立的状态、一次操作的结果、操作前后的变化分别回答不同问题 | 守恒律写在类型上一次。操作保证写变化，未改部分优先自动推断 |
| `pure`、`inout` 和函数类型契约 | 调用方要知道允许的副作用、独占修改对象和高阶回调义务 | 私有普通无副作用辅助函数允许推断。公共纯度和可变性承诺应可见。Taut 的 `pure` 可与显式 `inout` 共存，逻辑层需把更新建模出来 |
| `.as(T)`、`.as?(T)`、`.as!(T)`、`.wrapping_as(T)` | 分别表示要求静态成立、失败返回空、允许检查失败陷阱、主动选择整数回绕或截断 | 普通代码优先展示前两项。后两项在系统编程中必须能明确选择。不得因证明超时改变失败语义 |
| `match`、`.match { … }`、`.match(Pat)`、`let … else`、`?`、`??` | 分支求值、管线末端匹配、布尔谓词、局部解构、传播失败和提供后备结果各有用途 | 简单传播用 `?`，失败有特定处理时用 `let … else`，真正多路行为用 `match`。前后缀共用一个语义实现 |
| `@linear`、`enum`、`Option`、`Result`、`defer` | 资源是否允许放弃、允许什么后续动作、失败是否保留资源、退出时执行什么，语义不同 | 必须完成或显式交还的资源用线性类型。常规清理用库和作用域。使用时优先让类型签名说明状态 |
| `assert`、`invariant`、`decreases` | 人可以提供局部事实、归纳关系和良基度量。强自动化也需要稳定的手动入口 | 首先尝试自动推断。失败后只提示最小缺失事实，保留作者为稳定性显式固定的法则 |
| `ghost`、量词、`by`、`std.proof`、`@verify.*` | 库作者要表达抽象模型、证明构造、验证边界和外部证据来源 | 按导入和任务展示，普通函数不默认生成策略、触发器和证书参数 |

### 同一事实可以有四种写法

用 `0 ≤ i < 16` 推出 `0 ≤ 2i < 32`。[名义类型](evidence/cases/01_nominal.taut.txt)、[透明别名](evidence/cases/02_alias.taut.txt)、[参数精化](evidence/cases/03_param.taut.txt)、[前置条件](evidence/cases/04_pre.taut.txt) 均由 Taut 验过，四份导出在 Lean 中各有一条无 `sorry` 的定理。把同域的两种 ID 混用，[名义类型拒绝](evidence/logs/06_wrong_id.log)，[透明别名接受](evidence/logs/42_alias_mix.log)。

如果只留下 `requires`，开发者每次调用都要重新说明 ID 的业务身份。如果只允许名义类型，局部一次性约束就需要额外取名、构造和解包。建议把四项组织成选择指南，避免工具要求统一改写。

### 一次边界校验已经可以很简洁

以下是[当前可检查并运行的代码](evidence/cases/64_opt_exit.taut.txt)，`-1` 是样例有意选择的外部失败约定。内部接口也可以返回 `Option`。

```taut
pub type Slot = Int where 0 <= self && self < 16
pub pure fn twice(i Slot) Int
    ensures result >= 0 && result < 32
{
    i.raw() * 2
}

pub pure fn parse(i Int) Int {
    let s = i.as?(Slot) ?? { return -1 }
    twice(s)
}
```

[`let Some(s) = i.as?(Slot) else { return -1 }`](evidence/cases/65_let_else.taut.txt) 同样可用。失败沿调用链返回空时，[`Slot.try_from(i)?`](evidence/cases/41_typed_option.taut.txt) 已通过检查。当前 [`?? return -1`](evidence/logs/09_coalesce.log) 裸写解析失败。建议保留 3B.2 的便利写法计划，将其展开为已有发散分支并复用清理和线性消费规则。边界一次校验的落地不依赖它。

对八种返回整数的写法，MIR 分别运行 `-1、0、1、15、16、17` 六个输入，八组均符合预期。故意把 15 的预期结果改为 29，八组都进入错误分支。[原始结果](evidence/mir.tsv)记录 `main()` 返回值。没有测量这些写法生成的机器指令数。证明消去冗余分支仍需核对目标代码。

## 3. 编译器应该替用户承担哪些工作

### 3.1 优先补齐集合的入口状态与变化关系

在 [taut-kit 的 SourceMap.add_file](https://github.com/taut-lang/taut-kit/blob/8b9a97a60faf4695c22ec7aa4b27072145d9b23c/diag/source_map.taut#L288) 上取独立副本验证整个 `diag` 目录。原函数以追加前的长度作为文件 ID，再把文件放进列表。下面是 [13 组变体](evidence/kit.tsv) 中最有区分力的结果。

| 改动 | 实测 | 解释 |
|---|---|---|
| 仅保留原契约 `result >= 0`，删掉 `if id >= 0` 包装 | [通过](evidence/kit/simple.log) | 长度非负已可被现有工具利用 |
| 在此基础上故意漏掉追加 | [仍通过](evidence/kit/no_append.log) | 返回值的范围约束没有要求状态改变 |
| 保留追加，增加 `ensures result + 1 == len(self.files)` | [通过](evidence/kit/frame.log) | 可以证明返回最后一项的索引 |
| 漏掉追加，保留上述关系 | [V1004](evidence/kit/frame_bad.log) | 成功区分了错误实现 |
| [改为追加两次，返回第二项索引](evidence/kit/frame_two.diff) | [仍通过](evidence/kit/frame_two.log) | 返回最后一项不能保证恰好新增一项 |
| 正常实现，写 `ensures len(self.files) == old(len(self.files)) + 1` | [V1005，无法判定](evidence/kit/length.log) | 当前 SMT 编码只接受变量或简单字段作为 `old` 的参数 |
| 尝试 `result == len(old(self.files))` | [V1005，旧值符号未声明](evidence/kit/id_written.log) | 另一种自然写法也未解决快照问题 |

[编码器位置](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/crates/taut-prove/src/smt/encode/exprs.rs#L181)。此处应优先扩展 `old` 的**可支持纯表达式**，避免新造 `old_len`、`unchanged_len` 等专用语法。

建议为入参在入口创建逻辑版本，先支持长度和纯字段投影，再支持索引、纯函数和不可变视图。对 `old(xs[i])` 应证明入口时索引有效，并明确 `i` 也取入口值。复用逻辑模型即可，避免在运行时复制整个列表。外部可变存储和原子读需要明确观察事件，不可当作普通纯值捕获。

对于 `add_file`，最小验收是证明 ID 等于旧长度、长度增加一、旧前缀不变、新项对应输入。这四个性质中，后两项最好由通用追加操作的序列法则和库契约推导。以后每个调用点无需重写四条量词。

### 3.2 把“契约不足”与“实际程序错误”分开提示

一个名为 `inc` 的函数只修改 `Counter.n`，保留 `Counter.id`。对[调用者验证未改字段](evidence/cases/22_frame.taut.txt)会通过，故意同时写坏 `id` 会[被拒绝](evidence/logs/23_frame_negative.log)。这说明[现有字段修改摘要](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/crates/taut-verify/src/checker/contracts_post.rs#L154)在此例已经有效。

但下面三种表达对调用方有显著差异。

| 写法 | `ensures c.n == old(c.n) + 1` 在调用处的结果 |
|---|---|
| [直接内联更新](evidence/logs/47_inline.log) | 通过 |
| 提取为无后置条件的[公开函数](evidence/logs/24_implicit.log)或[私有函数](evidence/logs/40_private.log) | 两者均给出 `V1004`，输入 `c.n = 0, c.id = 0` |
| [给被调用者补一条变化关系](evidence/cases/25_explicit.taut.txt) | 通过。[把更新改成加二](evidence/logs/26_explicit_negative.log)会在被调用者处被拒绝 |

对报告输入执行同一个 `inc` 实现，[MIR 得到新值 1](evidence/mir/inc_at_zero.taut.log)。给出的输入不能复现声称的加一错误。调用者从现有摘要推不出这个关系，拒绝采信是合理的。诊断应标出缺失的保证及其来源，例如“`inc` 可能修改 `n`，当前契约没有约束新值。建议确认 `c.n == old(c.n) + 1`”。在真正执行成功复现前，显示为抽象反例。

私有无别名、效果明确的更新可以推断精确摘要，按实际依赖缓存。公共 API 可由 IDE 提供已验证的候选契约，并由作者确认是否承诺给调用方。禁止用实现细节偷偷强化已发布接口。

### 3.3 自动推断不能替代业务语义

[资源池样例](evidence/cases/20_old.taut.txt)的 `record … where` 要求 `free + used == 16`。先扣减再增加能自动恢复守恒，中途退出触发 [E0422](evidence/logs/18_unbalanced.log)。但完全不操作也保持守恒，因而[被接受](evidence/logs/19_nochange.log)。增加一条 `ensures self.used == old(self.used) + 1` 后，[无操作版本被拒](evidence/logs/21_old_negative.log)。这是应当保留给业务作者的一条信息。

[线性预留票据](evidence/cases/27_ticket.taut.txt)在按值消费方法中正常通过，遗漏或重复消费均触发 `E0821`。只读取字段的普通函数同样不能擅自消耗票据。线性纪律负责限制使用次数，还需要额外的状态关系解释“消费是否完成了真正的发布”。[WasmVM 的未验证与已验证模块](https://github.com/taut-lang/wasmvm/blob/c38a41eb1d8ebe7431e6a57f938b0fd6656cf514/core/module/module.taut#L240)和 [Kova 的封存票据](https://github.com/taut-lang/kova/blob/8a5ff0d2618a1023035572d0f1ed74321c2f485d/ir/types.taut#L467)提供了可复用的类型设计。

`@verify.unique_result` 和 `--audit-specs` 已存在于本次主线快照。[双解样例](evidence/logs/33_unique_weak.log)给出 `n = 2` 时的 0 和 1，恒零规格[能通过唯一性检查](evidence/logs/34_unique_wrong.log)。建议继续显式启用唯一性。将独立领域要求单独记录，允许合法多解。

## 4. 低心智负担最依赖同一意图跨写法保持一致

从上述样本中有意选了 22 个通过 Taut 的写法，生成 Lean 文件并用 Lean 4.36.0 逐个执行。[原始矩阵](evidence/lean/summary.tsv)中 22 个进程全部返回成功，但仅 8 个文件有义务且未出现独立的 `sorry` 行，9 个文件含占位证明，5 个文件生成零义务。这个集合刻意覆盖难点，不能当成全项目的证明率。无占位也不代表源到模型已证等价。

| 现象 | 实际证据 | 应把工作放在哪里 |
|---|---|---|
| 普通纯辅助函数 | [私有推断版本](evidence/lean/37_pure_helper/TautSpec.lean.txt#L42)跳过调用者的义务。显式 `pure` 后生成命题但出现 `sorry`。[对照证明](evidence/contrasts/Check51.lean.txt)只需展开和算术 | 所有导出读取同一份已解析的纯度和依赖。不能要求为 Lean 重写成内联表达式 |
| 模式匹配和命名常量 | [布尔表达式版本](evidence/lean/55_inline_slot/TautSpec.lean.txt)自动证明，[范围匹配版本](evidence/lean/49_const_match/TautSpec.lean.txt)留下 `sorry`。前、后缀枚举匹配在样本中均留下占位 | [展开后反身性](evidence/contrasts/Check49.lean.txt)和[枚举分类](evidence/contrasts/Check50.lean.txt)即可闭合本例。复用类型化模式的判定事实 |
| 无注解循环 | [计数累加](evidence/cases/30_loop.taut.txt)在 Taut 直接通过，改错增量[被拒](evidence/logs/32_loop_bad.log)。无注解导出 0 条，有两条不变量和一个度量时[导出并证明 3 条](evidence/lean/31_loop_hints/TautSpec.lean.txt#L42) | 把引擎已验证的循环摘要和推导依据共享给导出器。若终止性尚未证明需单列，不能要求用户为导出手抄不变量 |
| `inout` 与 `old` | [方法导出为 0 条](evidence/lean/20_old/lean4_manifest.json)，[顶层函数样例](evidence/lean/25_explicit/TautSpec.lean.txt#L46)有两个未关联的新旧状态参数，前提绑定在新值上 | [Lean 对照](evidence/contrasts/Check25.lean.txt)证得原形式不能普遍成立。将入口前提放在旧值上，按实际状态转换连接新旧值。对照中的更新是手写模型 |
| 带契约的函数参数 | [Taut 正例](evidence/cases/57_callback.taut.txt)能验证回调，错误闭包触发 [E0504](evidence/logs/58_callback_bad.log)。[Lean 导出](evidence/lean/57_callback/TautSpec.lean.txt#L42)只保留 `Int → Int`，失去非负结果保证 | [Lean 对照证明](evidence/contrasts/Check57.lean.txt)用常量 −1 函数否定无约束命题，补入源回调契约即可证明。增加策略强度解决不了缺失的前提 |

该高阶例子值得作为独立回归。源程序已经能直接写出 `f pure fn(n Int) Int requires n >= 0 && n <= 1000 ensures result >= 0`。验证器、导出器和库接口都要保留“对每个满足前提的输入，回调保证非负结果”。如果目标逻辑暂时不能处理，报告应指向函数类型契约这一缺口。

[5 个独立对照](evidence/contrasts/)均由 Lean 重跑，未用 `sorry`。其中三项是给生成的同一命题补证明，另两项证明需要修正命题。原始导出文件未修改。另有[内联 Lean](evidence/logs/54_lean_hint.log)和[本地策略](evidence/logs/56_tactics.log)两条独立样例。后者的源参数是 `Int`，回执呈现为 `Nat`，与[策略桥的类型投影](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/crates/taut-prove/src/tactic_bridge.rs#L174)相符。本例加零恒等式本身在两种域都成立。若要把证明提升为程序级结论，须记录解释关系或额外验证条件。

## 5. 对照长期上限，哪些能力真需要扩充表达方式

[TypeExpr](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/crates/taut-syntax/src/ast.rs#L694) 已有命名、动态接口、元组、带契约的函数和定长数组。另有[隔离证明层](https://github.com/taut-lang/taut/blob/9cb2171c0eadb92ba63e0f44a2dbd765f08943d9/docs/DECISIONS.md#L108)，支持用户归纳声明、宇宙参数和小核策略。不能只因普通类型表达式没有任意依赖函数，就判定 Taut 无法实现 Lean。也不能因为已有证明核项表示，就宣称普通 Taut 源码具有完整 Lean 精化和元编程能力。以下评估沿用[上轮外部系统调研](../taut-formal-horizon-2026-12-17/landscape.md)。

| 能力 | 当前承载方式 | 真正的扩展位置 |
|---|---|---|
| SPARK、Dafny、Flux 风格的低标注验证 | 类型、API 契约、纯谓词、循环和摘要已有入口 | 推断、摘要传播、定理重用、失败解释与证据缓存。日常语法可保持不变 |
| 规格充分性、关系性质与跨版本演化 | 普通纯函数、输入输出记录、逻辑关系和成对执行 | 用库表达观察量、允许差异、往返与守恒。两个历史或两个执行实例先以显式参数区分。只有反复出现的跨状态绑定难以表达时，才研究专家层命名快照 |
| 高阶回调、集合、顺序可变状态 | 函数契约、`inout`、`old`、量词和幽灵集合 | 参数前后置的变型规则、可变集合的入口值和帧推理。先补现有语义 |
| Iris、Pulse 式共享资源 | 线性记录、幽灵代码、库定义的权限与不变量 | 需要可核验的资源转移、原子不变量的作用域和跨步模拟。线性次数本身不足以保证共享操作正确。若现有作用域无法强制资源归还，可在证明环境内增加受检查的绑定形式 |
| TLA+、Quint、Event-B | `StateMachine`、枚举事件、模型属性、普通状态谓词 | 在协议库中表达事件、公平、停顿、进度及历史。优先验证真实转移映射，见[上轮选举实验](../taut-formal-horizon-2026-12-17/landscape.md#model-export)。普通函数无需学习时序算子 |
| 完整 Lean、Rocq 级元理论及不同逻辑 | Taut 可以承载项、环境、解析器及检查器，`std.proof` 提供局部证明 | 指定版本的 `.lean` 模块可原样加载、构建和独立重放。若进一步要求用 `.taut` 直接编写全部依赖证明，需要独立设计依赖绑定、宇宙、消去、精化和元策略环境。跨逻辑采纳另证解释关系 |
| 编译验证、硬件、时间、概率、浮点成本 | 类型化 IR、目标信息、纯模型、库属性与程序观察 | 为 ISA、执行时间、舍入和概率提供定义、模型及对应证明。使用领域库的开发者才需要指定相关假设 |

**保留 `old` 的默认含义。** 对顺序函数，默认指当前函数入口。将来若要表达异步挂起前、线性化点或循环头的旧值，优先用显式幽灵快照绑定，避免让同一个词随上下文改变时间点。共享内存读取是否一致仍需单独证明。

**让通用语言、库和专家环境各自有明确职责。** 用户写普通 Taut 代码。项目选择校验策略和允许的公理，CI 处理重放和证据缓存。库作者提供可复用的序列、票据、协议、时间、误差等法则。独立证明模块负责具体证明和高级抽象。把复杂功能藏在几十个必须逐函数填写的属性里，同样会造成语言膨胀。

## 6. 建议如何取舍和验收

### 近期纳入已有任务的顺序

1. **3A.1 和 3A.2 优先修复证明目标与回执。** 高阶回调保留契约，私有纯度推断传给导出器。对每条源要求显示未生成、未支持、待证、已核验和采用的假设。模板、`sorry` 和零义务不能显示为 Lean 已证明。用第 4 节矩阵做重构差分。
2. **3A.3 先完成单 `inout` 的具体状态转换。** 入口前提、新旧状态、返回值和帧必须有关联。把集合长度快照列为随后紧接的子集，避免把容器、共享别名和原子模型一起塞进首个切片。以 `add_file` 的零次、一次、两次追加作为验收题。
3. **3B 和 3C 降低操作成本。** 沿用已有唯一性检查，增加来自独立调用方的契约建议。优先处理私有状态摘要、循环事实复用和抽象反例解释。`?? return`、冗余转换提示可以继续做，但应确保前后两种写法在失败、短路、清理和线性资源上行为一致。
4. **3D 检验可复用性。** 用 Keel SharedRing 证明生产者写入、发布、重试和退出时谁持有哪项资源。用 [Kova](https://github.com/taut-lang/kova/blob/8a5ff0d2618a1023035572d0f1ed74321c2f485d/ir/module.taut#L189) 验证“已有符号返回旧索引且不追加，新符号只追加一次”。至少两个项目共用同一个序列追加法则。
5. **长期保持兼容边界。** 维护两套不同验收。一套测 Taut 编写的 Lean 工具链对原有源码和证明的兼容，一套测普通 Taut 用户在不编写 Lean 时可以自动获得多少同等保证。二者分别报告，不设相互阻塞的发布条件。

### 一项新语法什么时候值得引入

- **新增**要能指出一项此前无法无歧义表达的含义，或普遍存在且容易出错的重复结构。先给出普通库、编译推断和语法方案在同一题目上的对照。
- **保留**只要它承担独立语义，或在高频任务中显著改善可读性、局部性、错误定位与重构稳定性。罕用的 `old`、量词与线性类型都有独立价值。
- **合并**优先合并编译器内部处理路径，保留同一语义在不同上下文下的自然写法。需要确认错误位置、求值顺序和临时值生命周期均未改变。
- **删除**需要证明确实没有独立含义，可机械迁移，关键场景不增加用户判断、标注、样板与调试成本。仓库搜索零次只是调查起点。

### 怎样测“心智负担足够低”

把同一功能和保证固定下来，交叉安排熟悉和初次使用 Taut 的开发者完成四道题。分别是把整数改成受约束 ID、把内联更新提取成私有方法、修复重复追加、处置票据发布失败。每题观察首次正确完成时间、查文档次数、作者必须决定的事实数、为了求解器重写的行数、错误地削弱契约的次数、等价重构后的证明改动和增量 P95。应另外记录运行期开销与可信假设，防止以弱化性质换取简短代码。

本次仅做了代码和工具实验。没有用真实用户测试验证偏好，因此“某种写法更易学”仍是待验证的产品判断。建议默认教学路径按常见任务组织，IDE 按错误和上下文逐步展示额外能力，新手不必先读完整的形式化工具目录。

## 7. 实验与复现说明

- 环境为 Apple arm64，固定 Taut `9cb2171c`，`taut-cli --no-default-features`，Rust 1.100.0，Z3 5.4.2，Lean 4.36.0。扫描 Taut 的 `std`、`packages`、`apps` 与八仓指定文件。以[路径清单](evidence/files.txt)和[源文件统计器](evidence/census.rs)为准。
- [9 组仓库测试](evidence/tests.log)共 86 项通过。[66 个独立语法小程序](evidence/logs/results.json)有 45 个通过、21 个被拒。包含故意改错、语法不支持和验证信息不足场景，不能用作语言正确率。第 2 节的范围例、调用者、循环、线性资源、规格审计、高阶函数、Lean 自动化与失败出口均有源文件。
- [MIR 执行](evidence/mir.tsv)共 17 次，[真实目录变体](evidence/kit.tsv)共 13 个，[Lean 导出](evidence/lean/summary.tsv)共 22 组，[定理对照](evidence/bridges.py)共 5 个。MIR 观察结论不外推到其他后端。独立 Lean 对照未证明整个翻译器正确。
- 所有改动和替换在临时目录进行。正式项目仓库无代码修改。本报告针对固定主线，未合并的工作树及后续提交可能不同。[从原始提交重跑的日志](evidence/reproduced.log)显示两次结果符合相同的断言。

从报告目录执行下述命令会创建新临时目录，工作区需要包含版本清单中的 Git 提交、本地 Cargo 依赖、Lean 4.36.0、Z3、Python 和 Rust。脚本保留结果目录供查验。

```bash
bash evidence/reproduce.sh ../../../..
```

