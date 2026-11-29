# V1.2 难度信号试验（2026-11-29）

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial** · 离线评分试验

## 问题与规则

V1.1 给 Lehmer 等价题和 Beurling 序列刚性题打了 T1。本试验从锁定的 Formal Conjectures 提交重建同一候选集，检查两条保守的 V1.2 加权规则：

1. 声明文档明确说当前问题/表述等价于一个具名猜想或问题时，建议升至 T4。
2. 定理对任意实数序列量化，同时含 little-o 与 Filter/Tendsto 渐近条件，并精确断定该序列就是素数序列时，建议升至 T4。

单独出现 `conjecture`、`open`、`infinite`、little-o、Filter 或无界定义域都不触发。调分仅作为试验建议；原始 V1.1 分数和档位完整保存在数据中。

## 数据与复现

输入是 1,950 条 `category research open` 声明，来自干净提交 `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`。完整语料可从该提交重建，本目录只保存规范化全语料 SHA-256、完整的触发/样本条目、指标和校验结果，没有复制约 1.7 MB 的全量语料。

```powershell
python -B methodology\experiments\rubric-2026-11-29\run_experiment.py `
  --upstream <Formal-Conjectures-checkout> `
  --out <temporary-output-directory>
```

实际复现命令：

```powershell
python -B methodology\experiments\rubric-2026-11-29\run_experiment.py --upstream 'D:\科研工作\gacha-runtime\upstream' --out 'D:\科研工作\gacha-runtime\tmp\gacha-rubric-study\repo-reproduction'
```

结果：上游提交、1,950 条记录、四档总数和规范化语料摘要均通过检查；全语料 SHA-256 为 `749936111088a83a4745deaba29ab5e9af0dad466fb958d1224ae001bc62871e`。D 盘临时输出与目录内 `results.json` 相同。没有运行 Lean，也没有读取或改动 state。

## 前后计数

| 档位 | V1.1 | V1.2 建议 |
|---|---:|---:|
| T1 | 1,298 | 1,296 |
| T2 | 367 | 366 |
| T3 | 189 | 189 |
| T4 | 96 | 99 |

三项上调，占全语料 0.154%：`OeisA51903.conjecture1`、`Erdos951.erdos_951.variants.beurling` 和 `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge`。前两项是开发样本；第三项的原文明确关联 Berge–Fulkerson 猜想。

## 样本检查

两条开发样本是先前实际抽中的 Lehmer 等价题和 Beurling 刚性题，不计入独立抽样。独立样本使用固定种子 `86766`，从原始四档各抽 4 条，共 16 条；完整声明头、命题、来源说明及逐条备注保存在 `results.json`。

独立样本（按 V1.1 档位）：

- T1：`AndrewsCurtis.andrews_curtis_conjecture`、`WeierstrassCurve.Affine.NumberField.strongBSD`、`OeisA113258.conjecture`、`OeisA255916.conjecture_3`
- T2：`Green69.green_69.variants.elekes_szabo`、`Erdos408.erdos_408.parts.i`、`Erdos996.erdos_996`、`Erdos1083.erdos_1083`
- T3：`Green97.green_97.variants.toroidal`、`Erdos838.erdos_838.parts.i`、`Erdos357.erdos_357.parts.ii.bigO_version`、`RamseyNumbers.ramsey_number_five_five`
- T4：`Erdos643.erdos_643.parts.i`、`Erdos409.erdos_409.variants.sigma_isTheta`、`Erdos409.erdos_409.parts.i.isBigO`、`Erdos33.erdos_33`

抽样中没有触发项，但出现至少两个明显的 T1 偏低信号：Andrews–Curtis 猜想和强 Birch–Swinnerton-Dyer 猜想。V1.2 没有覆盖“文档直接命名某个著名猜想”的一般情况，因为在 1,950 条中泛化这个判断容易误升那些可由具体例子解决的短声明。`Erdos1083` 也是 T2 渐近命题，但不具备“序列被精确识别为素数序列”的刚性形式，因此规则不升档。

另检查了带反例说明的 `Erdos329.erdos_329.variants.converse_implication`：文档说结论部分有具体反例，同时指出整条蕴含的真值仍等价于开放的 Sidon 密度问题。规则没有把“counterexample”或一般“equivalent”词命中直接变成 T4。`OeisA113258.conjecture` 是存在性、见证形状的声明，可作为短证书候选，但本试验没有核出其具体见证，故不把它计为已验证的短证书或误升案例。

## 结论

保留 V1.1，不做全量切换。窄规则修正了三个具体低估，但只影响 0.154% 的冻结语料，独立样本又显示它漏掉多个直接命名的深问题。16 条人工检查只用于发现明显边界，不能估计总体误判率或证明 V1.2 无误升。后续若要使用，宜先建立独立标注集，专门核对具名猜想、渐近刚性、有限见证和含具体反例的声明。
