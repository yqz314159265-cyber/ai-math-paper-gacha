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
