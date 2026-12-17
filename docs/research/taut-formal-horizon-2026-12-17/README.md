# Taut 的形式化能力上限与 Lean 兼容路线

2026-12-17 · 技术决策建议 · 基于 Taut `ae0f917e`、Keel `efdc985a`、meta `05ef159`，实验基线为 Lean 4.36.0

扩展阅读见[其他形式化语言与工具对照](landscape.md)。该篇逐项对照 Taut 既有研究、S1–S7 现状与外部工具，附同题评测方案。

## 1. 目标与决策

**保留用纯 Taut 完整实现 Lean 4 的长期目标。为兼容承诺指定版本和验收条件。用可以独立验收的工程能力衡量 Taut 在哪些方面超越了基线。** 两项工作共用一套验证基础设施，按不同的标准发布。Keel 首先需要声明的规格、抽象算法、可执行代码和机器行为之间的对应证明，可以在完整 Lean 前端交付前得到收益。

建议团队对外分别回答三个问题。

| 承诺 | 用户实际能做的事 | 能支撑承诺的证据 |
|---|---|---|
| 覆盖 Lean | 现有 Lean 用户带着源码、工具链配置和数学库迁入，能自行扩展语言、构建和重放 | 分版本的内核、源码、元编程、构建和自举兼容矩阵，列出例外 |
| 让 Taut 程序易于验证 | 普通开发者写出一次业务约束，工具检查实现、发现规格遗漏，返回可复现的反例 | 同任务下人工标注量、重复检查、可解释反例、独立复核率、延迟和二进制成本 |
| 让结论跨工具成立 | 审核者能离线回答“这份二进制在何种机器、哪些假设下满足哪条要求” | 从源程序到目标行为的证明链、每次翻译的适用条件、仍然依赖的公理及外部组件 |

**最值得自研的部分是 Taut 程序的语义、证明义务的生成与核验、工具之间的语义对应，以及能反复消去业务复杂度的库。** 让已有求解器和证明器继续承担搜索工作。把完整 Lean 当作通用性压力测试，持续用 Keel、Kova、Gantry 检验系统编程价值。两组反馈缺一不可。

**建议先看一个实测差异。** 同一选举负例只改一处守卫，Taut 内置模型检查从找到反例变为模型内穷尽通过。两版的 TLA+ 和 Quint 导出文件却逐字节相同。用 Quint 实跑，导出模型始终停在初态，独立手写对照能复现双主。最急需补的是每次翻译是否保留了目标性质。[查看完整复现](landscape.md#model-export)。

## 2. 现在站在哪里

### 2.1 已有可用基座，下一处风险在命题身份

- [共享类型域](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/type_domain/mod.rs#L354)已经有名义类型、精化、表示枚举和目标指针位宽的统一入口。[Pure-Taut 证明核](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/packages/taut-kernel/README.md)已有算术、等式、位向量及依赖类型组件。[依赖类型检查器](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/packages/taut-kernel/dep_check.taut#L1)采用受步数限制的弱头归约和双向检查。[内部项表示](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/packages/taut-kernel/dep_kernel.taut#L22)含自己的 `Fix`。这些可以复用，但与 Lean 导出环境逐项兼容、检查算法可靠、编译后的检查器实现正确，需要分别取证。
- [当前分类器](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/diag.rs#L40)按证明描述中的字符串和证明层级判断五类义务，[ProofRecord](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/diag.rs#L118)保存描述、层级和位置。[现有回执](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-verify/src/receipt.rs)已有规格依赖摘要和假设信息。这里有一个可直接落入 3A.2 的改进点。**报告可以按文案归类，跨引擎采纳必须按结构化命题与上下文核对。** 比如 `old(` 是否出现在诊断文案中，不该影响一个状态转换的身份。仅凭这段代码不能断言已经发生错误采纳。
- [生态蓝图第十节](https://github.com/taut-lang/meta/blob/05ef159faa389efc1f3a1f44f82df6ad75ba0ada/blueprint/ecosystem-master-blueprint.md#L225)已经规划 Lean 验 Taut 证明核、翻译与自举。[冻结审计](https://github.com/taut-lang/meta/blob/05ef159faa389efc1f3a1f44f82df6ad75ba0ada/audits/architecture-rightsizing-audit-2026-12.md#L68)约束 Phase 3 的范围，并在文首明确暂停 Pure-Taut Lean 内核。保留该顺序。**Lean 检查 Taut** 用于制约编译器和证书检查器，**Taut 实现 Lean** 用于独立性和兼容性。若两条链都从同一个错误导出器取命题，双重通过仍会遗漏同一个语义偏差。

### 2.2 实测一 · 建立首批 Lean 回归语料

从指定 Git 快照取仓库已提交的 Lean 源文件，临时目录构建，按根定理导出依赖闭包，解析导出文件核对根名称和公理，再调用六个检查入口。每组清单含根名称、哈希、版本、退出码和日志。

| 语料及记录 | 根定理选取 | 导出记录 | 检查入口通过 |
|---|---:|---:|---:|
| [CoreTautSoundness](evidence/core.json) | 15 个列出公理的根 | 278,848 | 6/6 |
| [TautKernelMetatheory](evidence/kernel.json) | 44 个领域定理 + 60 个规格定理 | 266,387 | 6/6 |
| [KeelMetatheory](evidence/keel.json) | 408 个领域定理 + RV64 和 AArch64 各 87 个自动义务 | 596,503 | 6/6 |
| 合计 | 701 | 1,141,738 | 18/18 |

三个导出包共 58,162,725 字节，包内公理声明均为 `propext`、`Classical.choice` 和 `Quot.sound`。各根实际依赖可能更少。六个入口为 `leanchecker`、`leanchecker-paranoid`、`lean4lean`、`nanoda_bin`、`con-leche`、`con-ron`。同一内核的模式和移植版有共同来源，不能按六个独立实现计票。参见 [Lean 外部内核与导出规范](https://lean-lang.org/doc/reference/latest/External-Kernels/)。

**这次量到的是可供未来 Taut 实现追赶的正例基线。** 依赖闭包有重叠，两个架构下也有对应命题。没有使用待开发的 Pure-Taut Lean 检查器，没有由当前 Taut 重新生成全部规格，没有测全量 Mathlib，无法从 18/18 推出操作系统正确或 Lean 兼容度百分比。

### 2.3 实测二 · 同一个结论可以有不同的信任成本

挑选 [Keel 的 ring_next_pos](https://github.com/taut-lang/keel/blob/efdc985a5d906713a8bfc667e9be71f0b53a7011/core/ring.taut#L39)，参数是 UInt64，前提限制在 32 位无符号范围。其[已提交的 Lean 定义](https://github.com/taut-lang/keel/blob/efdc985a5d906713a8bfc667e9be71f0b53a7011/proofs/lean4/TautSpecDefs.lean#L1486)和[回绕定理](https://github.com/taut-lang/keel/blob/efdc985a5d906713a8bfc667e9be71f0b53a7011/proofs/lean4/KeelMetatheory.lean#L2811)给出数学语义 `(x + 1) mod 2³²`。

| 实验 | 结果 | 可得结论 |
|---|---|---|
| [手写 QF_BV](evidence/ring/Compare.smt2) 查询原分支与“截到 32 位、加一、零扩展”是否可不同 | [Z3 返回 unsat](evidence/ring/z3.log) | 该编码下未找到差异，求解器断言二者等价 |
| 故意改为直接 64 位加一 | `sat`，输入 `0xffffffff`，正确结果 0，错误结果 `0x100000000` | 反例能区分错误位宽。错误版本是实验对照 |
| [Lean 的 bv_decide](evidence/ring/RingNative.lean.txt) 证明对应位向量命题 | [依赖清单](evidence/ring/RingNative.log)多出 `bitvector_claim._native.bv_decide.ax_1_5` | 执行策略对信任成本有影响 |
| [基础位向量定理、omega 和 decide](evidence/ring/RingAgreement.lean.txt) 证明同一命题，再连接到 Keel 导出定义 | [该位向量命题只依赖 propext 和 Quot.sound](evidence/ring/RingAgreement.log)，四个根的闭包只含三个标准公理，[另经三个入口重放](evidence/ring/replay.json) | 同一业务结论可以选择更小的假设集合 |

在固定版本中，`bv_decide` 的[位爆破证明代码](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean)调用 [nativeEqTrue](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Lean/Meta/Native.lean)。这是本例的依赖来源，不宜据此否定该策略或推广到所有版本。**兼容模式应能运行两种脚本，严格发行模式按实际依赖决定哪份证据达标。** 一个实用优化是先用快速策略求解，只对超出预算的结果异步重构证明。

这里 SMT 与 Lean 公式由人分别编写，Lean 证明连接了位向量形式与既有 Lean 定义。没有重放 Z3 的证明证书，也没有验证 Taut 源码到导出定义、真实 Kova 指令到位向量的两段映射。这两段恰好是下一轮最有价值的工作。

## 3. 怎样验收完整 Lean 兼容

锁定 `Lean 4.36.0 + leanexport 3.1.0` 作为第一条实验基线。再选与该工具链匹配的 Mathlib 提交和依赖锁文件。每次升级同时跑旧版与新版，给出新增语义、例外和迁移清单。[Lean 的精化与编译流程](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/)把用户代码、核心项和执行分层，恰好提供了按层交付的边界。下表 L1 至 L5 仅用于描述本报告的兼容进度，与 Taut 现行 L0 至 L2 验证引擎分级分别计量。

| 层 | 纯 Taut 应实现的实际内容 | 该层的退出条件 |
|---|---|---|
| L1 证明交换 | 流式读取名称、宇宙、共享项、声明、依赖与公理，保留原始顺序和身份 | 三组语料根及依赖完整可追溯，版本不支持、缺失、截断和无法处理的声明都有明确结果。能读取文件只算 L1 |
| L2 独立内核 | 宇宙多态与 `imax`、实例化和替换、定义相等、证明无关、投影、归纳族及递归器、消去限制、商类型和字面量规约 | 无需宿主 Lean 就能检查导出包。运行 [Kernel Arena](https://arena.lean-lang.org/) 正负例、701 根样本及锁版 Init、Std、Mathlib 的声明闭包。已知错误接受为零，逐项公布错误拒绝、未支持、超时和崩溃。严格策略拒收额外公理单列 |
| L3 源码与精化 | 解析、宏卫生、隐式参数、类型类、强制转换、合一、模式匹配、终止性、模块和错误定位 | 从未修改的 `.lean` 构建，一边产生的核心声明能在另一边复检。对公开类型、定义体的必要计算行为、实例解析、公开属性及预期失败样例做差分 |
| L4 元编程与库 | `Lean.Meta`、`Elab`、用户命令、策略扩展、简化与重写、反射、解释执行 | 未修改的 [Mathlib](https://github.com/leanprover-community/mathlib4) 和代表性第三方插件能从源码重建，核对定理签名、依赖公理与计算样例。允许不同证明项，禁止替换目标或静默补公理 |
| L5 独立工具链 | 编译器、运行时、模块缓存、Lake 工作流、语言服务、FFI 与原生扩展接口 | 清洁环境移除宿主 Lean 后完成指定生态构建、测试和滚动自举，保留官方实现作独立对照。`.olean` 二进制互换、原生插件 ABI、编辑器协议分别列版本承诺 |

对“完整实现”的口径需再明确一层。**能执行 Lean 编写的前端和标准库**已经可能带来源码兼容。**前端、运行时、内核、构建工具均由 Taut 源码实现**是更严格的实现语言目标。分别记录复用了哪些上游源码、哪些通过适配、哪些仍需系统库。数学定理库可继续用 Lean 源码构建，全量手译会产生一份长期分叉的 Mathlib，降低兼容性。如果目标还包括在 `.taut` 文件中直接表达所有 Lean 构造，建议先提供独立证明模块与名称映射，让普通可执行代码继续遵守 Taut 的资源和效果规则。

**有两条应贯穿 L1–L5 的验收线。**

1. 兼容性差分。用独立基准记录预期声明及公理白名单，防止把目标换成更弱的定理。可参考 [Lean Comparator](https://github.com/leanprover/comparator) 和 [Lean 证明验证指南](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)。正确拒绝、检查器异常和未覆盖必须分开。遇到参考实现分歧，保留最小样例，按书面语义仲裁。
2. 可靠性证明。从 `check(env,d) = accept ⇒ env ⊢ d 合法` 开始，分别证明规则、实际算法、解码器、缓存和编译后行为之间的联系。再向声明环境语义和模型健全性推进，公开元理论假设。[Lean4Lean](https://github.com/digama0/lean4lean) 与 [con-leche 的证明思路](https://leanprover.github.io/con-leche/con-leche-proof-idea.html) 可作互补参照。运行再多正例也不能代替此项。

## 4. 其他系统究竟在哪些方面更强

衡量“强”必须固定维度。逻辑能表达什么、给定公理能推出什么、程序员写多少注解、机器能自动找到多少证明、结论能否落到硬件，答案可以完全不同。以下按 Taut 要解决的问题选择参考系统。优先级是建议的投入顺序，未做跨工具同题性能排名。

| 方向 | 值得借鉴的系统与机制 | Taut 可落地的结果 |
|---|---|---|
| P0 验证器本身 | [Boogie 验证条件生成的逐次校验](https://arxiv.org/abs/2105.14381)和[前端到中间验证语言的模拟证明](https://arxiv.org/abs/2404.03614) | 为每次翻译产生可检查依据。先处理分支、定宽、错误出口和未修改字段，直接约束导出器 |
| P0 自动证明 | [Isabelle Sledgehammer](https://isabelle.in.tum.de/website-Isabelle2025/dist/Isabelle2025/doc/sledgehammer.pdf#page=3) 的引理筛选与重构、[Why3](https://www.why3.org/doc/technical.html) 的多证明器驱动、[Lean-SMT](https://arxiv.org/abs/2505.15796) 的证明重构 | 同一义务可切换搜索器，缓存可重放的证明或引理集。失败分成翻译缺口、搜索失败、重构失败和资源不足 |
| P0 设计与规格充分性 | [Alloy](https://alloy.readthedocs.io/en/latest/language/commands.html) 的实例与反例搜索、[TLA+ 工具](https://lamport.azurewebsites.net/tla/tools.html) 和 [Apalache](https://apalache-mc.org/docs/apalache/index.html) 的状态与时间性质检查 | 给开发者展示两种都满足规格但外部行为不同的执行。标明状态域、步数、公平性，有限检查结果只对相应范围负责 |
| P0 易写的系统程序 | [Verus](https://verus-lang.github.io/verus/guide/) 的执行、规格和证明分离，[Viper](https://www.pm.inf.ethz.ch/research/viper.html) 的权限与局部堆推理，[F* Pulse](https://fstar-lang.org/tutorial/book/pulse/pulse.html) 的分离逻辑 | 在类型、所有权和效果上生成局部义务。对独占借用自动推导哪些字段没变，普通路径消除重复判空、判界和状态检查 |
| P1 并发和恢复 | [Iris](https://iris-project.org/) 的资源不变量与逻辑原子性，[RefinedRust](https://plv.mpi-sws.org/refinedrust/) 的自动化精化，[IronFleet](https://www.microsoft.com/en-us/research/publication/ironfleet-proving-practical-distributed-systems-correct/) 的多层模拟与活性，[FSCQ](https://pdos.csail.mit.edu/projects/fscq.html) 的崩溃恢复规格 | Keel 先证单个槽位的所有权和发布，再证并发历史、进度与恢复。调度公平性、持久化顺序另立假设 |
| P1 编译与系统交付 | [CompCert](https://compcert.org/man/manual001.html) 的语义保持，[CakeML](https://cakeml.org/) 的已验证编译与自举，[seL4](https://sel4.systems/Verification/proofs.html) 的精化及[假设清单](https://sel4.systems/Verification/assumptions.html) | 对稳定的核心变换做一次通用证明，频繁变动的优化做逐次校验。交付时列出目标、启动代码、汇编、硬件、外部调用和设备假设 |
| P1 优化与成本 | [Alive2](https://web.ist.utl.pt/nuno.lopes/pubs/alive2-pldi21.pdf) 的有界翻译校验，[Sail RISC-V](https://github.com/riscv/sail-riscv) 的指令语义，[CakeML 空间成本](https://cakeml.org/oopsla20.pdf) | Kova 先验证一条位宽优化到指定指令序列，分开报告语义、最坏空间、静态尺寸和实测速率。循环展开上限不能代替归纳证明 |
| P2 实时、概率和数值 | [UPPAAL](https://uppaal.org/) 的时钟模型、[PRISM](https://www.prismmodelchecker.org/) 的概率模型、[KeYmaera X](https://keymaerax.org/) 的混合系统、[Gappa](https://gappa.gitlabpages.inria.fr/) 的舍入误差 | 由实际项目需求触发。先让 MCU 项目明确任务周期、抢占、时钟和执行成本，再谈截止期。每项工具保留自身模型和证明范围 |

### 更强的数学基础应独立演进

- **与 Lean 同一基础内做深**。优先完善数学库互用、归纳、反射、代数求解、自动引理选择。对比基线应包含 Lean 自己的 [grind](https://lean-lang.org/doc/reference/latest/The--grind--tactic/) 和 [vcgen 验证条件生成](https://lean-lang.org/doc/reference/latest/The--vcgen--tactic/Overview/)，避免用手写证明的弱基线夸大提升。
- **对逻辑本身做形式化**。借鉴 [MetaRocq](https://metarocq.github.io/) 将语法、类型理论、检查算法与擦除证明分层，逐条声明规范化等假设。借鉴 [Metamath 的 set.mm](https://us.metamath.org/mpeuni/mmset.html) 将逻辑、公理与可复检推导显式化。若确实需要更强的集合论假设，设立独立理论和版本，公开新增公理的传递影响。
- **对不同基础做互操作**。[Cubical Agda](https://agda.readthedocs.io/en/latest/language/cubical.html) 提供可计算的单价性及高阶归纳类型，与 Lean 的[命题证明无关性](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/)及其等同性规则存在重要差异。可以在独立模块研究、编码或解释，不能直接合并两套内核归约规则。
- **按可证明的片段互译**。参考 [Lambdapi](https://lambdapi.readthedocs.io/en/latest/about.html) 和 [Lean 到 Dedukti 的编码预印本](https://arxiv.org/abs/2609.24604)。后者给出了 Lean 类型论一个大子集的保类型编码。由源系统能推出目标系统中的译文，逻辑上推不出任意目标证明都能回灌。最初只承诺布尔、整数、位向量、代数数据类型等有明确解释的片段。外部高阶定理优先在目标核中重构，无法重构时保留来源和额外假设。

## 5. 如何组织能力库，才能防止再度分裂

沿用 [D-04 至 D-06](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/docs/DECISIONS.md#L40) 的分层、VerifiedHir 和类型化 MIR。在现有验证条件生成处生成结构化记录，保留指向原始程序、语义版本和推导步骤的引用。不要再复制一个可执行程序中间表示。以下是数据职责，初期可以实现在已有模块中。

| 层 | 需要沉淀的资产 | 谁来校验 |
|---|---|---|
| 程序语义 | 类型域、溢出或回绕规则、错误与发散、堆和权限、效果、目标布局、原子操作语义 | 独立定义小步或大步语义，抽样差分解释器并逐个证明变换规则 |
| 证明义务 | 规范化命题、前提和量词、显式类别、父子关系、作用域、源码映射、语义依赖摘要 | 由生成器产生，独立检查拆分后的子目标连同附加条件确实蕴含父目标 |
| 证明与搜索 | 算术、位向量、等式、反射、归纳、资源代数、时序、特定领域引理 | 每类库交付规则、可靠性引理、证书检查器、有效及无效样例、成本基线 |
| 外部工具接入 | 支持片段、翻译、反例反投影、证明重构、版本与费用上限 | 能核验的部分由目标核重放。其余按外部假设、有限结果或未知处理 |
| 项目回执 | 原命题、采用的证据路径、未闭合环节、公理与信任组件的并集、构建物与环境摘要 | CLI、IDE、CI 和离线复核读取同一数据，展示层不再猜测证据性质 |

### 5.1 三种身份，四个独立问题

1. **源位置身份**定位到底是哪条要求、哪个函数或哪次调用。重命名、移动行号后可通过映射延续，始终保留原始位置。
2. **命题身份**由规范化后的上下文、结论、语义依赖和相关目标参数决定。归一化只用经过验证的规则，其他等价重构需要一条等价证明。不能把哈希相同当作等价推理方法。
3. **证据身份**记录工具与检查器版本、证书、翻译证明、公理、构建目标及资源限制。相同命题的多份证明可以共存。策略变化时重新判定可采纳性，无需重复搜索。

四个问题分别是**在证什么**（现有五类义务）、**覆盖多大范围**（全称、有限全集、给定界限）、**得到了什么**（证成、反例、未知、未支持、异常）、**项目是否接受**（核验方式与允许的假设）。例如一个在深度 16 内已核验的结论可以完全正确，仍不足以关闭无界活性要求。模型若是精确有限系统，穷尽全部可达状态可以证明该模型上的相应性质。

### 5.2 跨系统采纳有方向

给定源要求 `G` 和工具要证的 `T₁ … Tₙ`，发布时要能在声明的假设 `A` 下核验下式，且 `A` 中不能悄悄加入待证目标。

```text
A ⊢ (T₁ ∧ … ∧ Tₙ ∧ 翻译的附加条件) → G
```

这里的子结论须先在同一解释下表达。若工具通过证伪求解，要求**源反例一定能映射为目标反例**，才可从目标无反例推出源性质。过近似产生的反例可能无法回到真实程序，需要回放并验证输入、路径和观察结果。欠近似搜索到的真实反例有价值，其余分支仍然开放。跨层优化要按允许的行为集合判断精化方向，输入更窄、异常消失、终止性改变等情形另列义务。

开发模式可快速使用 Z3 等工具给出暂定结论。严格发行选择依赖最少的合格证明路径，验证整条路径上的所有前提、假设与工具。若两条路径对同一语义给出矛盾的可复核结果，隔离该义务并重放，保留最小分歧。多数投票没有逻辑效力。

**从已有实现生长。** [Taut Alethe 检查器](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/alethe.rs#L1)已声明一个受支持规则子集。以 [cvc5 的 Alethe 输出](https://cvc5.github.io/docs/latest/proofs/output_alethe.html)和 [Carcara](https://github.com/ufmg-smite/carcara) 对照，优先补真实项目中高频缺口。遇到 `hole`、未知规则、缺失前提、证明目标不匹配，严格路径保留未完成状态。跨工具标准尽量沿用原有证书格式，统一证据描述和采纳规则即可。

## 6. 自动发现设计问题的上限

### 6.1 实测三 · 审计通过仍可能与意图相反

[第三组实验](evidence/ring/Adequacy.smt2)固定同一个输入域，分别给出三种规格。用显式构造的函数见证验证可实现性，搜索同一输入的两个合法输出，再加入独立的验收例 `next(0) = 1`。[Z3 原始结果](evidence/ring/adequacy.log)如下。

| 规格 | 前提可满足 | 每个合法输入有输出 | 规格唯一决定输出 | 保证零的后继是 1 |
|---|---|---|---|---|
| 结果落在 32 位范围 | 是 | 是，取 0 | 否，输入 0 可得 0 或最大值 | 否 |
| 结果恒等于 0 | 是 | 是，取 0 | 是 | 否，求得输入 0、输出 0 |
| 到上界回绕，其余加一 | 是 | 是，取后继函数 | 是 | 是 |

前两行是人为设计的对照。**唯一性发现自由度过多，无法判断唯一的答案是否正是所需。** 最后一列也只约束一个输入。将它提升为独立的全域模运算法则，才能覆盖所有合法输入。若法则和实现由同一份错误表达式生成，需要外部样例、调用方需求或不同层次的模型提供独立信息。

**在 Taut 上交叉复现。** 从 `ae0f917e` 的干净快照构建 CLI，运行两个现有测试套件共 15 项，全部通过。将上述三种契约分别配上满足它们的[三个实现](evidence/taut/policies.taut.txt)，其中前两者都直接返回零。

| 原生检查 | 实测 | 该结果回答的问题 |
|---|---|---|
| [`--autoharness`](evidence/taut/harness.log) | 三个均为 `PROVED_CLEAN` | 这些输入上有无支持范围内的残余陷阱 |
| [`--trust-report`](evidence/taut/trust.json) | 整体 `GOLD`，三个后置条件函数均通过 | 实现是否满足各自声明的契约及报告涵盖的检查 |
| [`--spec-mutate`](evidence/taut/mutate.log) | 弱规格拦住 1/2，恒零与正确版本均为 `STRONG 2/2` | 当前契约能否区分这组局部实现变异 |
| [加入独立调用方](evidence/taut/intent.taut.txt) | [唯一诊断 V1004](evidence/taut/client.log)，L0 直接反驳恒零版本 | 实现与另一处独立声明的意图是否相容 |

这组结果表明，改变验证输入的收益可能大于更换求解器。建议优先做“调用方确实依赖哪些关系”的提取、展示与确认。独立条件要有对应来源，避免从待检验实现自动复制答案。

### 6.2 建议形成五层审计

1. 空真。检查前置条件可满足、分支可达、成功路径存在、断言删除前后是否改变可观察性质。对尚未证明可达的分支标明未知。
2. 可实现性。验证 `∀x. P(x) → ∃y. Q(x,y)`。可通过有限穷举、量词消去或构造见证完成。对可能发散、需要公平调度或输出依赖环境响应的程序，补充终止性、因果和策略约束。
3. 欠约束。保持 `@verify.unique_result` 显式启用。对调度、分配和并发用允许的观察关系，检查禁止的结果组合、资源守恒、隔离和历史一致性。允许多个合法输出。
4. 意图校验。从调用者用到却未写出的前提、参考实现、验收样例、编解码往返、守恒律、故障恢复和跨版本行为中提出候选义务。把两条可区分的轨迹交给设计者确认。主要变异对象要包括规格、假设、翻译规则和错误处理。
5. 需求闭合。需求映射到原始命题，再映射到实现、目标平台和可交付物。区分未列出需求、已列出但没有生成义务、已生成未证、已证但仍依赖外部假设。零义务不能自动显示为全部完成。

### 6.3 自动化与人体工学

**普通路径只表达业务差异。** 在 FFI、反序列化、设备和外部输入处验证一次，生成受约束的类型值。域内通过类型、线性所有权和已验证摘要传播条件。别名写入、共享状态变化、权限转移和外部调用会使部分事实失效，届时重新取证。仅在证明覆盖目标平台、失败行为和可观察副作用时删除动态检查。保留外部输入测试、故障注入和对编译器本身的独立回归测试。

**自动化按费用和证据质量升级。** 先做类型域、规范化、已缓存引理与 L0，再按命题片段分派线性算术、数组、位向量和等式。循环与状态机可用 [Spacer 的受约束 Horn 子句求解](https://microsoft.github.io/z3guide/docs/fixedpoints/engineforpdr/)或 [SyGuS](https://sygus-org.github.io/) 产生不变量，分别核验初始成立、一步保持、排除坏状态。归纳与高阶结论再尝试 Lean。大模型可以整理证明脚本、猜引理和解释反例，候选结果走相同核验流程。对无法闭合的义务，优先提示最小缺失事实和失败路径。

**交互速度依靠增量复用。** 每个子义务只追踪真正读取的类型域、契约、展开定义、目标参数与证明依赖。先复用证明，再尝试重新搜索。常驻 Lean 进程复用不可变环境，隔离模块选项、实例、宏和策略状态。CI 对同一输入做冷进程重放。压缩共享项、并行检查无依赖的声明，分开统计解码、精化、搜索、重构和核验的时间。自定义策略和元程序的结果必须重新核验。

## 7. 用具体工程验收

### 7.1 Keel SharedRing 纵切

[当前实现](https://github.com/taut-lang/keel/blob/efdc985a5d906713a8bfc667e9be71f0b53a7011/core/ring.taut#L402)包含 64 位单调预留票据、32 位回绕位置和 16 个物理槽位。这是三个不同的量。把位置回绕的证明直接移给票据生命周期，会漏掉代次、上界和所有权条件。

| 层 | 实现目标与必须闭合的义务 |
|---|---|
| R1 边界 | 校验入口和 `RingBase`，证明地址可达、对齐、不同区域不冲突，槽号与有效票据关联。对 `Option` 的 niche 另证哨兵排除、编解码互逆、嵌套回退和 ABI 行为 |
| R2 顺序 | 先用单 `inout` 与 `old` 描述状态、结果及未修改部分。将位置、已发布数、预留数及可见元素区分开。测试回绕、满、空、重试和上界 |
| R3 所有权 | `claim` 产生绑定队列和代次的线性预留，写入后变成已写票据。发布成功消耗票据，`WouldBlock` 必须保留重试权或显式完成安全回收。规定生产者退出、任务取消和中途停顿的处理责任 |
| R4 并发 | 建立具体堆、原子事件、抽象队列和资源间的模拟关系。逐条证明预留互斥、发布前不可见、发布后可见、没有重复消费。识别每个操作的线性化点及失败含义，另证进度所需假设 |

R3 首先需要回答一个业务问题。生产者 A 先占票后暂停，B 写完后收到 `WouldBlock`，谁仍然持有推进队列的义务？在 [分步发布](https://github.com/taut-lang/keel/blob/efdc985a5d906713a8bfc667e9be71f0b53a7011/core/ring.taut#L465) 与 [同步 push](https://github.com/taut-lang/keel/blob/efdc985a5d906713a8bfc667e9be71f0b53a7011/core/ring.taut#L507) 下，分别对返回值、外部可见消息和保留的资源提出关系。若某个失败分支按预期不可能发生，要证明不可达。这里提出的是待证性质，未判定存在可触发的运行错误。

R4 建议先在小容量、少量参与者上枚举交错和暂停，再用归纳不变量证明一般情形。对 Acquire/Release 和 CAS 的目标内存模型，可用 [herd](https://diy.inria.fr/doc/herd.html) 对照小型事件测试，再证明允许的硬件执行如何对应抽象事件。公平调度、票据持有者终将继续和有限重试次数是不同条件，安全性结论不能代替无饥饿结论。

另一个具体校准点在 [Taut 的分离逻辑模块](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/crates/taut-prove/src/sep_logic.rs#L35)。`is_frame_preserving_update` 接收抽样的外部资源，`verify_pcm_laws` 遍历传入的有限集合。它们可作为测试。若要据此发布对任意外部资源的保持性，需要全集覆盖证明或参数化的通用引理。此观察限于这两个接口，未发现它们被用于错误签发生产回执的证据。

### 7.2 其他项目如何检验复用价值

| 项目 | 比新增特性更重要的验收 |
|---|---|
| Kova | 先复用第 2.3 节的位向量定理，取实际 MIR、KIR 和目标指令，核对截断、扩展、分支及异常行为。再扩为重写规则的一般正确性和每次应用的条件检查 |
| Gantry | 用受约束 ID 和逻辑 `Option` 替代散落的哨兵约定，证明布局优化，报告净删掉的特殊分支及跨 FFI 保留的校验 |
| WasmVM | 让验证结果和对应字节、模块版本、特性集绑定。执行阶段复用静态事实，动态内存索引和外部调用仍按运行条件处理 |
| Carve、P9IR | 从已有转换中选一对语义等价改写，要求提取常量、辅助函数、改写匹配或抽取公共契约后，证明覆盖、假设及诊断质量不退化 |
| Taut 自身 | 用 Lean 独立核验验证条件生成与擦除，用 Taut 独立重放 Lean 核心证明。运行自举差分并记录共同依赖，任何一边都保留独立入口 |

以上为建议的任务集。本报告的实测见第 2 节、第 6.1 节和[全景对照第三节](landscape.md)，其他仓库没有在本次做运行性能测试。

## 8. 交付次序和止损条件

遵循[既有 S1–S7 决议](https://github.com/taut-lang/meta/blob/05ef159faa389efc1f3a1f44f82df6ad75ba0ada/verification/formal-frontier-and-language-audit-2026.md#L127)的原生内建、Pure-Taut 优先约束。本文的 Python 和 Shell 只用于复现实验。用户面对的是 Taut 的统一入口，新核验能力优先落入现有纯 Taut 包，现有 Rust 层渐进收薄。外部工具用于已有求解路径、提供候选、独立复核与差分对照。**不能要求用户自行装配一组脚本才获得 Taut 的承诺。**

| 已有窗口或触发条件 | 建议交付 | 如何判定可以继续 |
|---|---|---|
| Phase 3 保持冻结 | 在 3A.1 复用位宽样例，在 3A.2 从源头给义务定类并标明模板导出状态，在 3B.1 加入弱、错、准确三种规格对照，顺序推进 3A.3、3C、R1–R4 及既定生态验收 | 提取常量、辅助函数、分支重写不丢证据。移除前提、改变位宽或替换成错误规格时有对应结果。准确显示未知和额外假设 |
| 当前暂停解除后，兼容线第一步 | 用纯 Taut 重放导出包，先接 701 个根和 Arena，验证新内核不会默默借用宿主结果。同步保留官方 Lean 检查 Taut 的独立路线 | 正负样本、依赖闭包、异常处理和可用资源均有记录。先闭合 L2，再宣布下一个兼容层 |
| 程序语义线 | 首先证明纯函数及单状态转换的验证条件生成器正确，接着核验原子操作和选定的目标指令。将规则做成共享库 | 首个贯通样例可从声明的要求追到可执行产物。第二个项目复用同一语义定理，未复制一套证明脚本 |
| 兼容线继续 | 按 L3、L4、L5 逐步替代源码处理、元编程和工具链 | 用未修改的锁版生态完成迁移，报告人工补丁数量、原生依赖和版本升级成本。原始 Lean 继续作基准 |
| 领域扩展 | 有用户场景才立项实时、概率、混合系统、新逻辑基础 | 有无法用现有库经济完成的任务、清晰翻译关系、可复核结论和长期维护人。不能达标的留在研究区 |

**用同题评估收益。** 锁定输入、目标、规格、信任假设、资源上限和版本。先与现有 Taut、Lean 加自动化、同类工具各自惯用的工作流对照。无法对齐前提的任务单列。扩展[现有 Phase 3 基线](https://github.com/taut-lang/taut/blob/ae0f917e2d82d00a0ab595228649bd8686f62d55/scripts/bench_formal_phase3.py)，至少记录以下五组指标。

- 覆盖分母从需求或导出声明清单生成。统计漏生成、误接受、误拒绝、已证、未知、超时、崩溃、外部假设和反例重放率。各项标明是否相交。
- 对每个版本报告实际检查的证书规则分布、覆盖范围、独立重放结果，以及源语义到结论之间尚未核验的边数。
- 工程成本记录业务代码、注解、手写证明、共享库、适配代码、保留测试和被删分支。对同一缺陷记录首次有效反例时间与重构导致的证明改动。公共库成本按实际复用者分摊。
- 分离冷构建、热缓存、单行修改、公开契约变化、版本迁移与干净重放，报告 P50、P95、峰值内存与失效义务数。Phase 3 中 Keel 热复查 100 ms、单改 200 ms、常驻 Lean 30 ms 是目标值，本次没有实测这些指标。
- 交付层分开记录代码尺寸、最坏空间、吞吐和尾延迟，锁定编译器及硬件。证明语义保持只能说明优化有资格采用，实际是否更快仍需测量。

若一个新引擎只增加通过数，却没有减少未知、缩小假设、降低总维护成本或解决一类原先无法表达的性质，暂停其默认接入。若删除业务代码的代价是每个项目维护一套等长的镜像程序，回到语义映射和库复用环节。

## 9. 最终上限

**可以追求片段内完备、全流程显式追踪遗漏、每条采纳结论可追溯。** 对给定位宽的无量词位向量公式、给定有限转移系统的可达性等，可给出完备决策过程，并说明具体实现与资源限制。对通用程序的终止和任意非平凡语义性质，不存在总能停机并给出正确判定的通用算法。对足够强、一致且可有效公理化的算术理论，不能期望它证明所有算术真理，也不能在通常条件下由自身完成自身一致性的最终担保。详见[可计算性讲义](https://www.cs.cornell.edu/courses/cs4820/2012sp/handouts/turingm.pdf#page=16)和[不完备性定理的适用条件](https://plato.stanford.edu/entries/goedel-incompleteness/)。

一般证明搜索可能失败，与检查一份给定的具体推导是两项任务。异构内核可以降低共同实现错误的风险，不能从投票推出一致性。对没有写下、没有独立样例、也不能由约束推出的意图，工具可以提出区分性问题，不能替设计者唯一决定正确答案。

最有价值的终局是，普通程序员只写一次有领域意义的约束，工具自动处理常规推导，少数新算法由专家沉淀通用定理。指定版本的 Lean 项目可以直接进入同一工具链，外部专家可离线复核，性能优化受语义与成本双重约束。仍需人决定的假设、外部世界与未解问题都明确可见。

## 附录 · 复现本次实验

在本报告目录下执行。环境为 Apple arm64、Rust 1.100.0、Z3 5.4.2、Python 3.11+、Elan 中的 Lean 4.36.0 及上述六个检查入口。需要本地 Git 中存在指定提交和 Cargo 依赖缓存。脚本从临时快照构建。每次复用 `leanexport` 时应固定根顺序，改变根顺序可改变文件摘要。

```bash
set -eu
workdir="$(mktemp -d)"
python3 evidence/replay.py ../../../.. "$workdir/lean"
bash evidence/ring/replay.sh ../../../.. "$workdir/ring"
mkdir "$workdir/taut"
git -C ../../../../taut archive ae0f917e2d82d00a0ab595228649bd8686f62d55 | tar -xf - -C "$workdir/taut"
bash evidence/taut/replay.sh "$workdir/taut" "$workdir/checks"
```

[三包重放脚本](evidence/replay.py) · [位宽与规格脚本](evidence/ring/replay.sh) · [Taut 编译、测试及调用者对照脚本](evidence/taut/replay.sh)。复跑三包和位向量包均得到相同的导出摘要。Taut CLI 使用 `--no-default-features` 构建，显式设置 `TAUT_BIN` 使 CLI 测试实际执行。该实验不涉及生产代码生成性能。详见[测试日志](evidence/taut/replay.log)。

