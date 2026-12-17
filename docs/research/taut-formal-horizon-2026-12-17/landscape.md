# 形式化语言与工具全景 · Taut 应该学什么、自己实现什么

2026-12-17 · [总报告与复现实验](README.md) · 本篇面向语言、验证器及系统团队

## 一、先接回 Taut 已经做过的调研

我把既有文档分成定位、决定、实现和实验四类。下面引用的提交基线为 Taut `ae0f917e`、Kova `8a5ff0d`、meta `05ef159`。标为实测的是本次从快照复跑的结果。仓库历史数据和外部系统的公开结果均单列。以下优先选择有一手资料，且能给 Taut 提供不同能力的代表系统，不按市场热度或宣称的证明率排名。

| 既有材料 | 本次延续 | 需要校准的边界 |
|---|---|---|
| [早期语言格局](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/01-landscape-and-positioning.md#L55)和[分层验证引擎](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/03-formal-verification-engine.md) | 值语义、独占修改、局部快速证明、同源模型检查 | 语言能表达、工具已实现、证明可复核分别记录。旧版本的速度与覆盖百分比不外推 |
| [12 月 13 日实测及后续修正](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/research/2026-12-13-taut-verification-study/README.md) | 保留 122 个 AArch64 编码变异、跨语言语义方向、Lean 和缓存成本基线 | 最初报告中 56 个未知已有后续修正记录。建议用已有[固定样本](https://github.com/taut-lang/taut/tree/ae0f917e2d82d00a0ab595228649bd8686f62d55/benchmarks/verification/arm64_enc_mutations)做版本回归，不重复报旧缺陷 |
| [前沿审计 S1–S7](https://github.com/taut-lang/meta/blob/05ef159faa389efc1f3a1f44f82df6ad75ba0ada/verification/formal-frontier-and-language-audit-2026.md#L104)和[跨层测试治理](https://github.com/taut-lang/meta/blob/05ef159faa389efc1f3a1f44f82df6ad75ba0ada/verification/formal-testing-governance.md#L42) | 保留原生内建和 Pure-Taut 优先，沿用现有术语与阶段 | “减少 80% 标注”“95% 证书覆盖”等需先固定任务、适用范围、分母和可信假设 |
| [最佳实践第 7 节](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/formal-verification-best-practices.md#L356)和[元验证架构](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/meta-verification-architecture.md) | 简洁的可执行语言、隔离证明复杂度、小核、独立复核 | 第 7.2 节原先主动排除完整商类型、Mathlib 和自定义元策略。新目标应把这些能力放在兼容工具链与独立证明环境，在日常运行时代码保持原约束 |
| [能力矩阵](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/completeness-matrix.md#L8) | 用穷尽枚举避免新语法、新指令或证明规则静默跳过 | 检查 188 个枚举变体并记录 0 GAP、94 PARTIAL 是实现覆盖盘点。它不能推出语义可靠性或一般逻辑完备性 |

**一个容易被忽视的分母。** 仓库的[内部移植任务](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/benchmarks/verification/SCOREBOARD.md)记录 150 个任务全部判定正确。[外部原题报告](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/benchmarks/verification/SVCOMP_OFFICIAL_REPORT.md)记录 2,434 个任务与性质的组合，只判定 256 个，约 10.52%，其余 2,178 个未知。两个记录各有用途。前者适合检测回归，后者更能反映前端、语义和推理范围。该外部报告是仓库在选定题集上的自测，不能作为 [SV-COMP 官方竞赛](https://sv-comp.sosy-lab.org/2026/rules.php)排名。模型能表达、证明能找到、结果能独立复核还应各报一个分母。

## 二、S1–S7 到了哪一步

以下是对具体入口和测试的抽查，没有对所有实现做形式化认证。[本次固定快照的原生测试及 CLI 实验](evidence/taut/replay.log)包含 `formal_phase_a_s1` 的 9 项和 `formal_s2_s3_power_speed` 的 6 项，全部通过。测试名称说明意图，不能单凭测试通过确定某个内部算法必然被调用。

| 原路线 | 可以确认的基础 | 下一项具有区分力的验收 |
|---|---|---|
| S1 规格质量 | [变异引擎](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/packages/taut-kernel/spec_mutate.taut#L1)明确修改函数体并保留契约，[原生测试](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-verify/tests/formal_phase_a_s1.rs#L25)包含矛盾前提 | 增加规格自身变异、独立调用方和同输入双解审计。区分实现变异被拦截、契约有多解、契约唯一但与需求冲突 |
| S2 不变量 | [Spacer 路径](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-verify/src/checker/helpers_loops_spacer.rs#L1)已有纯标量循环回退，局部上限为 12 个变量、8 条路径，候选送回检查器 | 在留出的真实循环上区分无需合成、实际使用 Spacer、候选被拒、超出范围。优先补数组片段和跨迭代守恒 |
| S3 Lean 自动化 | [本地规则](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-verify/src/checker/contracts_kernel.rs#L1197)有位向量、等式和 Farkas 见证，[证明核](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/proof_kernel.rs#L227)有 RUP 风格规则 | 逐项核对支持的函数同余、整数整除、位爆破和证书格式。策略同名不能推出与 Lean 全功能等价 |
| S4 Kova | [有限规则检查](https://github.com/taut-lang/kova/blob/8a5ff0d2618a1023035572d0f1ed74321c2f485d/verify/rule_prover.taut)、[SMT 规则导出](https://github.com/taut-lang/kova/blob/8a5ff0d2618a1023035572d0f1ed74321c2f485d/verify/smt_export.taut)和[AEGraph](https://github.com/taut-lang/kova/blob/8a5ff0d2618a1023035572d0f1ed74321c2f485d/opt/aegraph.taut)已存在 | 对一个真实重写实例确认匹配条件、操作数位宽、异常及机器指令都进入检查。让优化版故意改错一位，检查发布门禁能否拦截 |
| S5 自动驱动 | [原生 autoharness](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-verify/src/autoharness.rs)跟踪参数前提和若干残余陷阱 | 输出输入域非空证据、未覆盖的函数与陷阱。分离“不触发检查”和“完成业务意图” |
| S6 稳定与证书 | [Mariposa 风格脚本](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/scripts/audit_mariposa_stability.py)、[Alethe 审计](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/scripts/audit_alethe_coverage.py)、[Rust 检查核](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/alethe.rs) | 统计真实项目生成的全部 SMT 义务中能独立重放的比例，逐条区分无证书、规则不支持、前提不匹配、重放失败。保留最小不稳定样例 |
| S7 元理论 | [CoreTautSoundness](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/proofs/lean4/CoreTautSoundness.lean#L2212)已有 `inout` 帧保持、幽灵擦除、RC 及原地复用定理。实际重放 15 个根 | 从一个现有抽象定理追到真实 MIR 和运行时。挂起与取消、跨 FFI 组合、信息流分别需要适用的观察模型及相应证明 |

**建议对现有承诺补一项共用验收规则。** 把同一模型或程序的可区分正负例送过每个出口。若结论应变化而导出结果没变化，先定位丢失了哪项语义。该规则比再增加一个求解器更能避免系统间的不一致。

<a id="model-export"></a>

## 三、实测发现 · 同源模型检查还缺什么

采用 Taut 自带的[简化选举负例](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/benchmarks/verification/standards/std11_raft_split_brain_unsafe.taut)，只改一个投票条件。原版允许已经投给 0 的投票者在同一任期改投 1，对照版只允许尚未投票时投给 1。两版使用相同字段、动作和不变量 `¬(l0 ∧ l1)`。[单行差异](evidence/model/guard.diff)可直接复核。该模型专用于测试，结论不涉及完整 Raft 或部署中的服务。

| 实验 | 原版 | 改动一处条件后 |
|---|---|---|
| Taut 原生 `modelcheck --no-cache` | [探索 19 个状态，找到 6 个事件的反例](evidence/model/original/result.log) | [16 个状态，模型内穷尽通过](evidence/model/control/result.log) |
| 同时导出 `.tla`、`.cfg`、`.qnt`、`.scope.json` | [四类文件分别执行 cmp 和 SHA-256](evidence/model/replay.log) | 每一对都逐字节相同 |
| Quint 0.35.0 直接模拟导出文件 | [未发现违反，示例轨迹一直停在初值](evidence/model/original/trace.itf.json) | 同样未发现违反 |
| 仅替换为真正的选举安全条件 | [仍未发现违反](evidence/model/simulate.log) | 同样未发现违反 |
| 用[独立手写的六事件模型](evidence/model/Election.qnt)表达两个版本，允许停顿 | [第 12 步出现两个领导者](evidence/model/original/election.log) | [在本次预算内未发现违反](evidence/model/control/election.log) |

Quint 采用 TypeScript 后端、种子 42、上限 100 条轨迹，每条最多 12 步。找到反例可以否定对应模型上的安全性，没有找到只能说明这次仿真结果。最后一行是定位差异的手写对照，未证明和源模型双向等价。

**原因可以直接在代码和产物中核对。** 对显式输入的 `impl StateMachine`，[TLA+ 渲染器](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/modelcheck/tla_quint.rs#L19)在[此文件](evidence/model/original/BadRaftState.tla)中列出变量和方法注释，没有可执行的初始谓词和转移关系。[Quint 渲染器](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/modelcheck/tla_quint.rs#L184)用类型默认值构造初态，动作逐字段写回原值，并固定 `safety_inv = true`。[导出文件](evidence/model/original/BadRaftState.qnt)直接显示了这三点。[CLI](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-cli/src/cli/check.rs#L1374)在这条路径先运行内部检查，再分别导出。原生检查确实找到了负例。此次未运行 TLC，也没有把该发现外推到预置协议、全部后端或已发生错误回执采纳。

**建议把它放到现有 3A.2 的证据范围管理和 3D.2 的并发验收中。**

1. 立刻按能力标明“结构模板”，导出成功、文件可解析、执行过外部工具、语义对应成立四个状态独立展示。没有映射的动作或不变量应列为未支持，不能签发外部模型已验证的结论。
2. 选定有限记录、枚举事件、守卫、拒绝和纯更新的子集，保留真实初始值、动作、观察量、不变量、状态边界与公平性。**仅恢复不变量不足以修复本例。**
3. 在小模型上对照初态、每个可达状态的带标签后继集合、拒绝原因和每个性质的真值。允许抽象时显式给出观察映射和停顿规则。把任一侧的反例回放到另一侧，辅助使用 [Quint 的模型驱动测试](https://quint.sh/docs/model-based-testing)。无界结论还需模拟和活性保持证明。
4. 把本次两版列为长期差分门禁。再加“只改初态”“只改不变量”“只改公平性”三组。文件不同只说明有变化，最终要比较可观察行为。把同一门禁复制到 Lean、SMT 和 MIR 翻译。

复现时先执行[总报告附录](README.md)的快照构建步骤，保留 `workdir` 变量。下面的 npm 安装仅在该临时目录中放置本次对照所需的固定版本。

```bash
bash evidence/model/replay.sh "$workdir/taut" "$workdir/model"
npm install --prefix "$workdir/quint" --ignore-scripts --no-audit --no-fund @informalsystems/quint@0.35.0
PATH="$workdir/quint/node_modules/.bin:$PATH" bash evidence/model/simulate.sh "$workdir/model"
```

[原生重放及摘要检查](evidence/model/replay.sh) · [Quint 仿真与对照](evidence/model/simulate.sh) · [原始输出](evidence/model/simulate.log)

## 四、数学证明与基础逻辑

| 系统 | 强项及机制 | 对 Taut 的决定 |
|---|---|---|
| [Lean 4](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/)、[Mathlib](https://github.com/leanprover-community/mathlib4)、[CSLib](https://github.com/leanprover/cslib) | 统一的依赖类型核心、可编程精化和策略，数学与计算机科学库可以作为真实规模的回归任务 | 唯一承诺完整实现的外部语言。用核心项互检与源码构建两条线追踪，不要求所有业务开发者学习证明环境 |
| [Rocq](https://rocq-prover.org/)、[MetaRocq](https://metarocq.github.io/) | 用归纳关系定义语言语义，把内核类型系统、检查算法与程序擦除本身作为研究对象 | 为 Taut 建立可执行的小语义和可证明的检查算法，标注元理论假设。先证最常用子集及端到端对应 |
| [Isabelle/HOL](https://isabelle.in.tum.de/)、[HOL4](https://hol-theorem-prover.org/)、[HOL Light](https://www.cl.cam.ac.uk/~jrh13/hol-light/) | 经典高阶逻辑与小型可信推理接口，适合让大型自动化最终返回内核可验证的推导 | 借鉴可扩展策略与受控定理构造。HOL 的类型非空、选择和等同性等条件跨系统必须明确，尤其不能抹掉 Taut 中可能为空的精化域 |
| [ACL2](https://www.cs.utexas.edu/users/moore/acl2/) | 可执行递归定义、终止、归纳与重写紧密结合，可把同一模型用于运行和证明 | 优先学习按函数递归结构生成归纳方案，沉淀编码器、解释器及状态转移的简化规则。规则需定向、带预算并防止反复重写 |
| [PVS](https://pvs.csl.sri.com/) | 谓词子类型和类型正确性条件把隐含的数学前提暴露为待证义务 | 精化值的每个入口、转换和消去都生成有来源的条件。尤其检查空子类型及隐含非空假设 |
| [Cubical Agda](https://agda.readthedocs.io/en/latest/language/cubical.html)、[Idris 2](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html)、[ATS](https://ats-lang.sourceforge.net/) | 分别展示不同的等同理论、零次或一次使用的类型信息、显式证明与资源视图 | 先借鉴后两者改进幽灵擦除、票据和资源消费。立方类型论独立研究，不能把新等同性公理加入所有 Taut 程序 |
| [Metamath](https://us.metamath.org/mpeuni/mmset.html)、[Lambdapi](https://lambdapi.readthedocs.io/en/latest/about.html) | 前者强调极简重放和显式公理，后者便于用依赖类型与重写描述别的逻辑 | 用于长期归档与跨理论实验。每个理论保存版本、规则、解释映射与可用方向，不承诺任意证明无损互转 |

若问“在逻辑强度上还能否超过 Lean”，先固定数学命题、现有公理和所用解释。引入原理论无法推出的新公理可以改变可证集合，也改变可信假设。不同等同性、构造性和归约规则并不形成单一顺序。实际系统项目最先受益的通常是能证明更多真实程序性质，以及同等保证所需人工更少。

## 五、日常编程和自动演绎验证

| 系统 | 适用工作 | 最值得进入 Taut 的机制和限制 |
|---|---|---|
| [Dafny](https://dafny.org/dafny/VerificationOptimization/VerificationOptimization) 与 [Boogie](https://github.com/boogie-org/boogie) | 以契约、可修改集合、终止度量和引理验证命令式代码 | 隔离高成本断言，按依赖控制展开，给用户指出拖慢求解的事实。依赖求解器的结果需另外标注证书状态 |
| [SPARK Ada](https://docs.adacore.com/spark2014-docs/html/ug/en/usage_scenarios.html) | 逐步从数据流、初始化和无运行错误推进到功能性质 | 每个模块明确防止哪些错误、还需要哪些外部检查。项目报告的金银等级不能直接换算为行业认证或同等验证范围 |
| [Why3](https://www.why3.org/doc/)、[MoonBit](https://docs.moonbitlang.com/en/latest/language/verification.html) | 多后端调度与日常语言内的证明工作流，MoonBit 经 Why3 送证明器 | 统一源码定位、会话重放和后端选择。换求解器不能丢失源命题，不在 Taut 内再造一整套平行程序表示 |
| [F*](https://fstar-lang.org/tutorial/book/)、[Low* / KaRaMeL](https://fstarlang.github.io/lowstar/html/)、[Pulse](https://fstar-lang.org/tutorial/book/pulse/pulse.html) | 用效果区分纯、状态和其他计算，显式建模堆，支持面向低层实现的提取 | 自动生成局部读写集合和帧条件。先处理顺序独占访问，再处理共享堆。语言证明与提取后机器行为仍需桥接 |
| [Liquid Haskell](https://github.com/ucsd-progsys/liquidhaskell)、[Liquid Fixpoint](https://github.com/ucsd-progsys/liquid-fixpoint)、[精化反射](https://arxiv.org/abs/1711.03842) | 从既有谓词与 Horn 约束推断精化，把受控函数等式引入逻辑 | 以用户已有比较式、类型和数组长度作候选。仅对总函数或已明确终止条件的片段透明展开，避免任意递归进入逻辑 |
| [Flux](https://flux-rs.github.io/flux/) 与 [Stainless](https://epfl-lara.github.io/stainless/) | 分别在 Rust 资源纪律和 Scala 函数式程序上验证 | 利用独占更新后的精确类型，自动推导集合长度、索引范围和树结构。对公开接口暴露必要语义，避免会随实现变化的过强摘要 |
| [Bend](https://github.com/bendlang/bend/blob/main/guide/GUIDE.md) 和 [BendTT](https://github.com/bendlang/bend/blob/main/bend2/bendtt.lean)、[Ora](https://www.oralang.org/)、[Zed](https://github.com/ZedPL/zedc) | 旧调研中的新语言样本，分别观察显式法则、领域约束与验证报告、数据流与静态约束 | 用于交互设计对照。独立法则应能检验多个实现。对尚无锁版同题数据的性能、覆盖或内核可靠性不沿用旧排名 |

**如何保持 Taut 简洁。** 让用户优先写 `type … where`、`record … where`、`requires`、`ensures` 及线性资源关系。自动推导能由类型、使用次数和读写集确定的事实。需要人为选择的语义如公平性、容许多解、失败后是否保留票据，通过库中的领域关系表达。证明策略、消去规则、量词触发器和资源模型留在库作者层。

## 六、Rust、C、Go 与跨语言验证

这里有三种值得同时保留的技术路线。**直接证明有契约的生产函数**最贴近编程体验。**把程序翻译成纯函数模型**有利于归纳和复合证明。**在已有程序表示上枚举执行或符号路径**更容易迅速给出反例。选哪一条取决于需要交付什么证据。

| 参考系统 | 可复用思路 | 与 Taut 的实际结合点 |
|---|---|---|
| [Verus](https://verus-lang.github.io/verus/guide/)、[VerusBelt](https://iris-project.org/pdfs/2026-pldi-verusbelt.pdf#page=1)、[Atmosphere](https://mars-research.github.io/doc/2025-sosp-atmo.pdf#page=1) | 分离执行、规格和证明，用线性幽灵资源表达真实内核协议。VerusBelt 针对重要子集给出语义基础 | 对 Keel 分别统计生产代码、证明代码、可信包装和外部依赖。不要从某个子集的可靠性推到全部编译器和系统 |
| [Creusot](https://creusot.rs/) 与 [Prusti](https://www.pm.inf.ethz.ch/research/prusti.html) | 借助借用纪律推理可变引用，Creusot 能表达借用结束时的值 | `old` 是进入前的快照，借用结束时的值指向未来。普通 `inout` 优先保留入参和出参的简单关系，确需跨借用推理才引入更复杂的资源规则 |
| [Charon](https://github.com/AeneasVerif/charon) 与 [Aeneas](https://github.com/AeneasVerif/aeneas) | 从 Rust 编译器表示提取结构，把可支持的程序翻译成函数式定义交给证明器 | 3A.3 最直接的参考。覆盖正常、错误、提前退出、调用和终止。原子共享指针不应套用独占记录的纯函数假设 |
| [Kani Autoharness](https://model-checking.github.io/kani/reference/experimental/autoharness.html)、[verify-rust-std](https://github.com/model-checking/verify-rust-std)、[CBMC](https://www.cprover.org/cbmc/) | 为既有函数构造任意合法输入，对内存与算术等性质做位精确的有界检查 | 给 `std` 的每类入口列举覆盖与未覆盖项目。输入假设、循环展开是否充分、环境桩和不支持的行为都必须可见 |
| [Frama-C Eva](https://www.frama-c.com/fc-plugins/eva.html) 和 [WP](https://www.frama-c.com/fc-plugins/wp.html) | 用抽象解释计算保守范围，以演绎验证处理剩余条件 | L0 可以给慢速证明器提供候选事实，回执须追踪这些事实如何成立。对可能别名或外部修改保守失效 |
| [VST](https://github.com/PrincetonUniversity/VST)、[AutoCorres2](https://isa-afp.org/entries/AutoCorres2.html)、[RefinedC](https://plv.mpi-sws.org/refinedc/) | 分别提供 C 程序的基础性证明、产生证明的抽象和精化所有权自动化 | 优先选择一个真实 FFI 函数，证明两侧认可同一内存布局、读写权限、生命周期和异常行为。直接声明 `extern` 正确仍属外部假设 |
| [Viper](https://www.pm.inf.ethz.ch/research/viper.html)、[Gobra](https://github.com/viperproject/gobra)、[Nagini](https://github.com/viperproject/nagini)、[VeriFast](https://github.com/verifast/verifast) | 把权限、堆谓词和模块契约复用于多个语言 | 为 Go、Python、C 等外部接口定义共同观察量，每种语言各自保留语义差异。不能仅因为能转成同一种 IR 就合并结论 |
| [Goose](https://github.com/goose-lang/goose)、[Perennial](https://github.com/mit-pdos/perennial)、[DimSum](https://plv.mpi-sws.org/dimsum/) | Go 子集到 Rocq、并发存储与恢复、多语言语义组合 | 为 llgo2 与 Taut 的边界分别定义值、内存、调用、失败和观察事件，检验库替换后客户行为是否仍在允许范围 |
| [SAW](https://github.com/GaloisInc/saw-script)、[KLEE](https://klee-se.org/)、[CPAchecker](https://github.com/sosy-lab/cpachecker)、[ESBMC](https://www.esbmc.org/) | 从已有中间表示和源码进行符号执行、组合验证或模型检查 | 复用既有跨语言研究的“源码保留需求、目标验证实际表示”两条链。对照程序要验证相同性质，逐条回放反例 |

有两个方向特别容易写反。通过验证模型保证源安全，需要源行为都被模型覆盖，即 `Beh(source) ⊆ Beh(model)`。要把源程序的安全性传到编译产物，通常需要 `Beh(binary) ⊆ Beh(source)`。两式都假设同一套观察、匹配的输入条件、环境关系和对未定义行为的明确处理。涉及活性时还要保留发散和公平性。参见[仓库跨语言专论](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/research/2026-12-13-taut-verification-study/cross-language.zh.md)。

## 七、求解器、证明证书、自动化和 AI

| 问题 | 对照系统 | Taut 应实现或接入的边界 |
|---|---|---|
| 量词少的日常算术和数据结构 | [Z3](https://github.com/Z3Prover/z3)、[cvc5](https://github.com/cvc5/cvc5)、[Alt-Ergo](https://alt-ergo.ocamlpro.com/) | 复用现有 L0 和增量 SMT。按公式片段和过去成本选择后端。交叉对照有助发现编码分歧，多个 `unsat` 不能替代可重放推导 |
| 位向量、浮点和数组 | [Bitwuzla](https://github.com/bitwuzla/bitwuzla)、[CaDiCaL](https://github.com/arminbiere/cadical)、[Lean 位向量自动化](https://lean-lang.org/doc/api/Lean/Elab/Tactic/BVDecide.html) | 把源算术到位向量、位向量到命题子句、子句到矛盾分别检查。LRAT 只直接处理最后一段，还要核对预处理、变量映射和原生计算依赖 |
| 内核化 SMT 结果 | [Alethe](https://cvc5.github.io/docs/latest/proofs/output_alethe.html) 与 [Carcara](https://github.com/ufmg-smite/carcara)、[CPC](https://cvc5.github.io/docs/latest/proofs/output_cpc.html) 与 [Ethos](https://github.com/cvc5/ethos)、[Lean-SMT](https://arxiv.org/abs/2505.15796) | 优先拓宽已有 Alethe 子集，量化真实未覆盖规则。只有高频缺口值得新增 CPC 路径。不能假设每个求解器都直接提供同一种完整证明 |
| 一阶定理和库检索 | [Vampire](https://github.com/vprover/vampire)、[E](https://www.eprover.org/)、[Sledgehammer](https://isabelle.in.tum.de/website-Isabelle2025/dist/Isabelle2025/doc/sledgehammer.pdf#page=3) | 从可见依赖中选引理，外部搜索后最小化前提。回到源逻辑重构，尤其审查类型擦除、非空域和高阶编码 |
| 自动找不变量或程序 | [Spacer](https://microsoft.github.io/z3guide/docs/fixedpoints/engineforpdr/)、[SyGuS](https://sygus-org.github.io/)、[Rosette](https://docs.racket-lang.org/rosette-guide/ch_syntactic-forms_rosette.html) | 利用失败见证修正有限模板。先让合成器输出循环不变量或短重写规则，所有候选走现有验证器。模板搜索耗尽只说明当前策略没有解 |
| SMT 可维护性 | [Mariposa](https://www.andrew.cmu.edu/user/bparno/papers/mariposa.pdf#page=1)、[Cazamariposas](https://www.cs.cmu.edu/~mheule/publications/cazamariposas.pdf#page=1) | 先测随机种子、等价重构、依赖重排和求解器版本扰动，再定位引发超时的量词或前提。修复优先采用更小引理或更精确摘要 |
| 规格与证明生成 | [verus-spec-check](https://github.com/verus-lang/verus-spec-check)、[AutoVerus 相关实现](https://github.com/microsoft/verus-proof-synthesis)、[LeanDojo](https://github.com/lean-dojo/LeanDojo)、[Aesop](https://github.com/leanprover-community/aesop) | 把规格检查、搜索、引理筛选、可控策略分开。AI 可以补证明和构造反例，不应自行放宽需求、隐藏假设或把未证明条件改为公理 |

**建议在每份库资产中保留七件东西。** 一个清晰定义、一个领域法则、一个可用算法、算法可靠性证明、一个证据检查入口、一组有区分力的正负例、一份成本基线。比如“定宽转换”一次交付后，Keel 可复用回绕定理，Kova 可复用位宽重写，Gantry 可以复用哨兵互斥，三个项目各自只需补业务前提。库版本变更按证明依赖精确失效。

## 八、协议、并发与设计错误

同一个“不会发生双主”至少可以在四种范围检查。有限参与者和有限步数，固定配置的全部可达状态，任意参数下的归纳定理，运行程序的每条具体历史。每升一级都要增加相应证据。

| 参考工具 | 适用问题 | Taut 可验收的进展 |
|---|---|---|
| [Alloy](https://alloy.readthedocs.io/en/latest/language/commands.html) | 对象关系、实例生成、约束冲突、结构反例。用 `run` 找设计实例，用 `check` 找违反断言的实例 | 在接口层直接给出两组都合法但冲突的权限、映射或布局，区分对象范围和时间范围 |
| [TLA+、TLC](https://lamport.azurewebsites.net/tla/tools.html)、[Apalache](https://apalache-mc.org/docs/apalache/index.html)、[TLAPS](https://proofs.tlapl.us/) | 显式状态、符号检查和演绎证明各有用途。时序模型明确状态转移、停顿、公平及可观察行为 | 对同一个协议分别保存有限探索结果和归纳证明。用[辅助变量](https://lamport.azurewebsites.net/pubs/auxiliary.pdf#page=5)表达历史和预言，在映射上证明不会额外限制真实行为 |
| [Quint](https://quint.sh/docs/model-based-testing)、[P](https://p-org.github.io/P/) | 可执行规格、状态机、事件序列和模型驱动测试 | 同一个失败轨迹可以进入模型解释器、Taut 测试和真实服务的确定性仿真。第三节的样例可直接做验收 |
| [SPIN](https://spinroot.com/spin/whatispin.html)、[NuSMV](https://nusmv.fbk.eu/)、[CSP/FDR](https://cocotec.io/fdr/manual/) | 分别侧重交错执行、符号时序验证和基于观察行为的进程精化 | 记录可达状态、死锁、接受环、拒绝事件和发散。不能只比较一个成功返回值来判定协议可替换 |
| [B / Event-B](https://www.atelierb.eu/en/presentation-of-the-b-method/b-and-its-different-languages/)、[Ivy](https://microsoft.github.io/ivy/decidability.html)、[IronFleet](https://www.microsoft.com/en-us/research/publication/ironfleet-proving-practical-distributed-systems-correct/) | 逐层细化、可判定片段中的协议推理、具体分布式实现的安全与活性 | 新增字段、事件或节点时生成不变量保持、抽象步骤对应和进度条件。优先尝试能稳定自动处理的量词结构 |
| [Iris](https://iris-project.org/)、[Diaframe](https://iris-project.org/pdfs/2022-pldi-diaframe-final.pdf#page=1)、[RefinedRust](https://plv.mpi-sws.org/refinedrust/) | 描述共享不变量、局部资源、逻辑原子性，自动搜索缺失或可保留的资源 | 把票据归属、槽位可写权和消息可见权分开。求解器可以提出还缺哪些资源，不能擅自把缺失资源加入调用前提 |
| [GenMC](https://plv.mpi-sws.org/genmc/)、[TruSt](https://plv.mpi-sws.org/genmc/popl2022-trust.pdf#page=1)、[herd](https://diy.inria.fr/doc/herd.html)、[Isla](https://github.com/rems-project/isla/blob/master/doc/manual.adoc) | 理解读从哪次写获得值、写入顺序和体系结构允许的执行，减少重复探索 | 同一个发布与读取样例，分别测试顺序一致、语言级原子和指定硬件模型。保留读取来源与事件图，不能只记录线程调度顺序 |

[Taut 的 DPOR](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/modelcheck/dpor.rs)和[公平环检测](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/modelcheck/liveness.rs)已有具体入口。优先审查事件独立性判定是否保留关注的性质、还原算法是否保留公平环、搜索截断如何反馈。对 SharedRing，最重要的反例包括“已写但尚未发布的槽位被观察到”“前序票据悬空，后续生产者永久等待”。前者需要安全性和内存可见性，后者需要活性和环境假设。

## 九、OS、编译器、硬件与专项上限

| 目标 | 参考系统 | Taut 项目的下一题 |
|---|---|---|
| 内核与系统架构 | [seL4 证明与适用范围](https://sel4.systems/Verification/proofs.html)、[capDL](https://docs.sel4.systems/projects/capdl/index.html)、[CertiKOS](https://flint.cs.yale.edu/certikos/publications/certikos.html) | 除了函数契约，还要定义初始权限分配、层间可观察行为、环境和硬件假设。Keel 从一个能力转移或队列界面做分层精化 |
| 持久化与恢复 | [FSCQ](https://pdos.csail.mit.edu/projects/fscq.html)、[Perennial](https://github.com/mit-pdos/perennial) | 为写入、提交、崩溃和重新启动定义允许状态。测试每个中断点，证明恢复结果和有界丢失条件 |
| 编译与自举 | [CompCert](https://compcert.org/man/manual001.html)、[CakeML](https://cakeml.org/)、[Bedrock2](https://github.com/mit-plv/bedrock2)、[Lean-MLIR](https://github.com/opencompl/lean-mlir) | 分层证明源表达式、控制流、SSA、目标行为对应。对稳定变换给一般定理，易变优化按产物复核。区分编译器源码正确、构建过程可复现、最终运行时可信 |
| 局部性能替换 | [egg](https://egraphs-good.github.io/)、[egglog](https://github.com/egraphs-good/egglog)、[VeriISLE](https://github.com/bytecodealliance/wasmtime/blob/main/cranelift/isle/veri/README.md)、[Alive2](https://web.ist.utl.pt/nuno.lopes/pubs/alive2-pldi21.pdf) | 等价饱和用于生成候选。对可能发散、有副作用、可能出错或带未定义行为的变换，逐一给出方向、条件和证据。单向精化不能直接登记为双向等式 |
| 内存与成本 | [Perceus](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/)、[Swift 独占访问](https://docs.swift.org/latest/documentation/the-swift-programming-language/memorysafety/)、[CakeML 空间成本证明](https://cakeml.org/oopsla20.pdf) | 在共享 MIR 引用计数阶段保留所有权依据，证明复用不改变可观察语义。另证无分配或空间上界，记录实际峰值与尾延迟 |
| ISA 与硬件 | [Sail](https://www.cl.cam.ac.uk/~pes20/sail/)、[RISC-V 模型](https://github.com/riscv/sail-riscv)、[SymbiYosys](https://yosyshq.readthedocs.io/projects/sby/en/latest/) | 编码解码互逆只能证明表示往返。再从独立 ISA 语义比较寄存器、标志、异常和访存。需要覆盖 RTL 时增加单独连接证明 |
| 关系性质 | [产品程序](https://pm.inf.ethz.ch/publications/EilersMeierMueller21.pdf#page=1) | 让两个执行实例共享公开输入，明确比较输出、事件、访问轨迹或成本，验证非干涉及不同版本兼容。编译后的观察差异需要独立处理 |
| 时间与控制 | [Lustre / Kind 2](https://github.com/kind2-mc/kind2)、[UPPAAL](https://uppaal.org/)、[KeYmaera X](https://keymaerax.org/) | 同步数据流、定时自动机与连续动力学适合不同问题。先在 Keel MCU 验证任务截止期，确定时钟、抢占、设备延迟和最坏执行时间来自哪里 |
| 概率和浮点 | [PRISM](https://www.prismmodelchecker.org/)、[Gappa](https://gappa.gitlabpages.inria.fr/)、[Flocq](https://flocq.gitlabpages.inria.fr/) | 概率结论保留分布、调度者和数值精度。浮点性质明确舍入、异常值、是否允许融合乘加，区分位级一致与数学误差界 |

## 十、下一轮同题联测

本表是后续实验设计。本次实跑了原生 Taut、Z3、Lean 检查入口和 Quint 的上述样例，其他项目来自公开论文、手册与源码，不据此推断速度或缺陷率排名。

| 题目 | 比较对象 | 同一把尺子 |
|---|---|---|
| A. 后继与编码器 | Taut、Lean `grind / bv_decide`、Dafny、Verus、Kani | 同一位宽、独立规格、正例和变异。统计弱规格存活、错误接受、正确拒绝、超时和手写量 |
| B. 容器与原地更新 | Taut、Flux、Creusot、Aeneas、SPARK、F* | 相同输入域和修改范围。只对一个元素写入，要求其余元素不变、失败行为一致。计量帧条件与循环标注 |
| C. 选举与滚动升级 | Taut、Quint、TLC、Apalache、Ivy | 利用第三节语料，比较各自范围下反例事件、可复现性、归纳证明依赖、对公平性的敏感度 |
| D. SharedRing | Taut、Verus、Iris、GenMC、herd | 固定参与者、容量、操作语义和内存模型后再比较。有限交错和无界线性化证明分别计分 |
| E. 后端替换 | Taut/Kova、Lean、Alive2、Sail | 同一观察语义下证明截断、扩展、异常和目标执行。通过后再测代码尺寸、吞吐和延迟 |
| F. 编译器与证明核 | 纯 Taut 候选、官方内核、Lean4Lean、Nanoda、con-leche 等 | 固定导出版本、正负语料、目标和公理预算。统计误接受、误拒绝、无法处理、内存、时间、证明依赖及编译器依赖 |

对每一道题公开输入、规格、环境、允许假设、原始结果和可重放产物。每个工具都允许使用自己的惯用工作流，额外模型和适配的编写成本照实统计。工具没有表达相应性质时标记不适用，防止把题目缩弱后再比较。可复用 [VerifyThis](https://verifythis.github.io/) 风格的人工证明挑战与仓库真实回归，两类样例分开统计。

### 最终取舍

- **Taut 必须拥有**程序语义、义务生成和采纳、证据检查、反例重放、增量依赖、低成本的常用推理、指定版本 Lean 的完整实现。用户看到的是统一工具链。
- **优先内化方法**的是 Liquid 推断、Dafny 的证明隔离、F* 与 Viper 的帧推导、Iris 的资源抽象、Event-B 的精化、Sledgehammer 的引理选择和带证明的编译优化。先解决真实项目里反复出现的义务。
- **保留外部独立性**的是参考内核、通用求解器、模型分析工具、ISA 规范和真实运行环境。独立对照实现不能全部由同一转换器生成。外部专用领域若没有稳定语义关系，结果保留为模型发现或明确假设。
- **暂不承诺**全量移植所有证明助手、无条件跨逻辑采纳、任意程序自动证明、仅凭通过验证删除所有测试。第一笔增量投入建议用于第三节的模型对应和[区分规格意图的门禁](evidence/taut/client.log)。这两项都可复用到全部工具链。


