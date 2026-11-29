# AI-Math-Gacha Engine V1.1

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29

## 一轮如何运转

协调者先读 `state/PORTFOLIO.json`。每个已领取的声明保留上游路径、声明全名、版本、研究负责人、尝试记录和一个可直接执行的下一步。重新打开工作区时，先看实际文件、计算输出和 Git 远端，再领取新题。队列是可重建的视图。排队的代理名不证明该代理进程仍在运行。

侦察员扫描锁定提交中直接附有 `category research open` 的声明。评分给出第一次搜索的成本估计：一个有短定义和有限可计算模型的断言适合冲刺；一句很短的无穷性猜想仍可能需要全新的数学方法。已经登记的同一声明跳过。侦察员推荐且有明确证据的题保留推荐理由，随机领取则保留种子、轮次和候选来源，两种选择分别记账。

主线代理先检查原题中被隐式绑定的变量、类型类、边界、原文与形式化之间的对应，再用整数计算、图枚举或符号恒等式寻找线索。有限计算记录范围、原始输入和重放命令。遇到已知结果，保留作者与来源。一个短实例核验通过后，要评估这条办法能否推到任意参数，再决定继续或换题。

| 难度 | 分配依据 | 何时调整 |
| --- | --- | --- |
| T1 | 有具体见证、有限模型或马上可验证的完整推导 | 一轮后仍缺可核验见证时复评 |
| T2 | 可编译一个关键归约，或者有可检验的反例搜索空间 | 找到决定性证书可降 T1，若仅剩新的全称论证则升档 |
| T3 | 可推进部分结果，主命题已有明确的结构障碍 | 保存缺口，轮流投入难题席位 |
| T4 | 现有方法对无界情形有可解释的障碍 | 保留创新席位，以不同证书或归约检验突破口 |

每轮记录新证据再分派。活动 T3、T4 席位之和至多为 `min(2, floor(总并发 / 3))`。本机让多个代理同时研究、编写证书，昂贵的 Lean 进程树串行使用同一个 D 盘缓存。这样数学搜索可以并发，编译内存仍有上界。

## 哪些结论可以发表

一份原题锁记录固定 Git 对象、声明、完整命题及必要的定义环境。求解时保留原题。遇到上游形式化和文献不一致，在题目报告中分别列出两者和受影响的推论。含开放答案占位的 `answer(...)` 声明要单独审核其语义；选择一个方便的答案本身不能成为结论。

每个新增形式结果进入 Lake 默认目标。发布前必须从项目根目录成功运行 `lake build`，逐项取得 `#print axioms`，并审核源文件中的未完成证明和绕过内核的语法。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。一张卡只有在原命题或其否定本身通过对应性检查、构建与公理审核后才记为 Solved 或 Disproved。已知的有限验证或归约记为 Partial。研究生命周期、数学结论、计算证据分别记录。

## 搜索方法

- **先搜索、后核验。** 在 Python 中找同余见证或有限图，把最终证书转成 Lean 内核可直接复算的整数或有限类型。
- **给筛法找反例。** 同一个筛选权重在完整剩余类和素数下标样本上可能有不同极限。分别证明两个结论，再检验迁移它们需要哪些假设。
- **构造同一函数值的两个原像。** 对欧拉函数，从奇数与其两倍开始配对，再利用互素乘法把局部配对放大。
- **保留证据链。** 每个具体下标、区间和图必须关联源定义及重放程序；有限正例不能替代全称证明。

## 断点与发布

在每份档案中写下最后完成的验证和下一动作。状态变更采用文件锁和同卷原子替换；若更新两份 JSON 之间进程退出，以档案为准重建队列。恢复前检查编译进程是否仍存活，避免因旧日志或锁文件重复启动。大缓存、临时证明探针与构建日志置于运行目录。Git 仅向本实验的公开仓库推送。

## 本地使用

下列命令在仓库根目录运行。`../formal-conjectures` 是上游只读副本。先检出档案中的固定提交，再运行缓存命令。使用随仓库发布的状态文件继续，无需重新初始化或覆盖档案。

```sh
git clone https://github.com/google-deepmind/formal-conjectures ../formal-conjectures
git -C ../formal-conjectures checkout --detach ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
lake exe cache get
python engine/coordinator.py rebuild-queue --state state/PORTFOLIO.json
python engine/coordinator.py sync --state state/PORTFOLIO.json --scan-path ../formal-conjectures
python engine/coordinator.py draw --state state/PORTFOLIO.json --worker sprint-local
python engine/audit.py --upstream ../formal-conjectures --manifest engine/claims.json
python engine/source_index.py --upstream ../formal-conjectures
python engine/dashboard.py
```

研究代理也可以是本机命令。运行 `engine/dispatch.py` 时指定代理名、上游路径、运行目录，以及双连字符之后的代理程序。调度器把题号、原题版本、工作目录、下一动作和轮次标识作为 JSON 写入标准输入。程序将 `attempt_id`、`route`、`action`、`next_action`、`disposition` 写到标准输出；`continue` 保留原卡，`release` 释放席位。报告 `solved` 或 `disproved` 还要提供位于 `attempts/` 里的 `evidence` 源文件。这两种报告先进入待审核。日志和成功响应先保存在运行目录，交接失败可重用同一响应。

例如，针对已经建立命题锁的题，`kernel_worker.py` 会尝试正、反两个方向，并保存每个方向的 Lean 输出。默认执行一轮；外层控制器可用 `--continuous` 连续领题，并用中断信号结束当前运行。需要建立新命题锁时，保留当前分配交给能够读取原题、构造证明的代理。

```sh
python engine/dispatch.py --state state/PORTFOLIO.json --upstream ../formal-conjectures --runtime ../gacha-runtime --worker sprint-local --turns 1 -- python engine/kernel_worker.py
```

Windows 上把工具链和缓存放到数据盘，在外层用 `windows_job.py` 限制整棵计算进程树。例如 `python engine/windows_job.py --runtime D:/gacha-runtime --log audit.log -- python engine/audit.py --upstream ../formal-conjectures --manifest engine/claims.json`。同一运行目录只开放一个编译通道。

里程碑核验前暂存本次完整成果，更新 README 的题表。`engine/checkpoint.py --upstream ../formal-conjectures --subject "..." --model "OpenAI Codex GPT-6" --date YYYY-MM-DD --status Partial --push` 会重新执行全审、核对暂存区、创建带署名的提交，并将远端主分支与审计过的提交号比较。多种结果同批发布时可重复传入 `--status`。

## 三张候选的抽签

每次正式领取从未尝试的 T1/T2 声明中抽至多三项，再等概率选中其中一项。优先选题材规则匹配的候选，优选不足三项时从剩余合格项补齐。选中项进入档案，其余两项下轮仍可抽。收据记录规则版本、命中词及其出处、种子、两份候选池摘要、三项的完整选择数据与选中位置。旧版单抽保留原记录。[规则实现](../engine/draw_rules.py)

## 常驻旗舰席与研究轮

每个研究轮给 FibonacciPrimes 固定一个 T4 席位。六席配置最多同时运行两张 T3/T4 卡，保留至少四席用于 T1/T2。档案里的 `round` 是调度事件编号，抽签、记录结果和调整分档都会增加它。实际研究轮单独编号。协调者按上轮证明的缺口提出下一条数学路线，开轮时固定源代码与已有定理清单，再让各卡并行工作。[研究轮登记](../state/RESEARCH_ROUNDS.json)

本轮必须交付一条开轮时尚未出现的旗舰定理。记录其所属模块、全限定名和源码摘要，实际运行 `lake build` 与 `#print axioms`。同轮须有独立 T1/T2 卡提交带文件的进展。旗舰新定理仍在攻坚时，其他席位可以继续工作。普通轮换和释放操作无法撤走已预留的旗舰在研席。用户暂停时停止研究和计算，保留已记录的工作与负责人以便恢复。

`python engine/flagship_scheduler.py capture --help` 和 `open --help` 给出基线及开轮参数。`log` 登记实际产物，`verify` 运行编译并保存公理输出，`complete` 检查证据并结束本轮。Windows 上沿用项目的 D 盘共享缓存和受限的串行验证进程。

## 读取当前状态与历史

主文件列出每张卡的状态、负责人、下一步和最近调度记录。完整候选快照、往期日志、原始三选一清单与审计收据按内容的 SHA-256 保存于同一仓库的 `state/history-shards/`。更改状态时先落盘不可变归档，再原子替换主文件。旧版完整 JSON 可用 `python engine/coordinator.py migrate-storage --state state/PORTFOLIO.json` 转换；命令在替换前后逐字段比对，不增加调度事件。

从仓库根目录运行 `python engine/coordinator.py history --state state/PORTFOLIO.json --attempt FibonacciPrimes --limit 5` 查看旗舰最近五条事件。省略 `--attempt` 可看全局历史，`show` 可导出还原后的完整档案。单独复制主文件时会缺少历史，备份须包含整个 `state/`。

## 独立魔鬼审稿人与单票否决

原始题意和固定 Lean 声明分别接受审查。任一解题代理可交付候选定理；内核审计通过后，协调者保存收据，状态进入 **Under-Review**。协调者为该声明另行派出一名新的审稿子代理。审稿人获得原始问题、锁定版本、候选证明和重放证据，不参与解题或修补该证明。运行登记记录独立调度的代理、实质贡献者和实际派工标识。公开署名说明谁签署了意见；这些记录可供外部追查，无法单靠身份字符串证明人的身份。

| 审查项 | 必须回答的问题 | 可复核材料 |
| --- | --- | --- |
| 题干保真 | 原文和 Lean 的量词、指标起点、正性、非空、非退化、等价关系、定义与例子逐项对应吗？ | 原文精确位置、上游 Git 提交及源码、依赖定义、差异分析 |
| 证明实质 | 全称、存在或否定命题的逻辑方向正确吗？见证满足每一个原始条件吗？边界例能否合法推翻全称断言？ | 关键引理、直接算术复核、潜在退化的逐条反驳 |
| 查重与归属 | 数学结论、具体见证、实际 Lean 证明各最早能追到哪里？谁先写出或移植了代码？ | OEIS 与评论、arXiv、MathOverflow、公开追踪库；保留搜索词、正面命中、无命中的检索范围和日期 |
| 内核与复现 | 锁定的原声明与重放类型一致吗？所有提交的 Lean 文件进入了构建和公理审计吗？ | 工具链、Mathlib 固定提交、全库构建、原题依赖锁、逐声明公理输出、原始日志与收据摘要 |

四项均通过，才按证明方向登记 **Solved** 或 **Disproved**。已知数学结论、已公开反例或既有 Lean 证明的移植登记 **Known-Formalized**，另署原作者与复核者。检索范围内未发现等价先行结果，且审稿人明确给出依据时，才可登记 **Novel-Candidate**。这是一项带日期、可被新证据推翻的优先权判断。

审稿人若证实卡池题干偏离原始问题，而结果利用了这个差异，数学状态与分级均为 **Statement-Bug**。保留原猜想、字面定理、审稿意见和原始内核收据，退出数学解题战绩。对其他项目的否决、来源不足或无法复现，保留待审或退修。修订证明、原题锁或关键依赖后要重新核验。同一代理不能在复审中替自己签字；协调者不能以另一份构建成功的日志覆盖否决。

具体的审稿员分派、按题审稿意见和复现证据分别收录在 [派工台账](../state/referee-dispatch/run-ledger.json)、各题报告的 **Adversarial Review** 一节与 [全库公理日志](../state/audits/)。

### 如何在自己的运行器中执行一次独立审稿

1. 在 `engine/claims.json` 中登记精确声明与证明，运行全库审计。可在一次构建中多次使用 `--emit CLAIM_ID RECEIPT.json`。将原始公理输出、逐条题干锁及最终成功行保存到 `state/audits/`。
2. 协调者在代理平台发起独立调用，交付锁定原题、数学原文、证明、在先出处和复现材料。`python engine/referee_dispatch.py record --help` 列出登记参数。填入平台实际返回的调用 ID、派出时间、审稿人和解题贡献者。仓库脚本记录已发生的派工，外部运行器负责启动代理。
3. 在相同工作树执行 `python engine/referee_kernel.py archive --attempt ID --receipt RECEIPT.json --transcript state/audits/RUN.txt`，核对全库公理原文、声明库存、原题与证明依赖。原题的整文件摘要和声明摘录的摘要各自记录。
4. `python engine/referee_dispatch.py prepare --attempt ID` 输出审稿模板。审稿人补齐四项意见、检索、边界、原创等级及署名建议，交回 `attempts/ID/review.json`。题目报告的 **Adversarial Review** 登载其判决与原始证据。
5. 收到审稿人返回的正式意见后，执行 `python engine/referee_dispatch.py finish --attempt ID --dispatch DISPATCH_ID`，再按 `python engine/coordinator.py apply-review --help` 所列参数入账。每份最终意见按内容归档，每次重派记录新的调用。`python engine/referee_gate.py --root . --verify-closures` 和 `--verify-publication` 分别重放许可与核对报告。发布 checkpoint 会再次执行两项检查。

固定上游仓库在自选路径时，将 `GACHA_UPSTREAM` 指向它。checkpoint 的 `--upstream` 会传给复审工具。签署内容及派工记录可逐份重放，代理身份的外部见证来自运行平台。

每题可在 `attempts/<ID>/review-inputs.json` 的 `files` 列表中逐项列出实验程序、原始结果、移植署名与许可证。审稿快照同时核验清单及所列文件；已签审的传统输入继续按原规则哈希。审稿意见、可变报告和 Lean 源码各有自己的核验路径。
