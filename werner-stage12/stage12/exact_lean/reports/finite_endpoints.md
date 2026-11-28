# 四参数协变前沿的有限维精确端点

记 $w=-\alpha$，$r=(dw-1)/(d-w)$，$\theta$ 为两个乘积系数的共同交换比率。半正定矩阵指二次型非负的矩阵。PSLQ 是搜索整数线性关系的算法。KKT 条件是约束优化的一阶驻点条件。

## 最优根

| 维数与目标 | 原始整系数最小多项式 |
| --- | --- |
| $d=29$ 的 $r_{\max}^{\mathrm{cov}}(29)$ | $130109262590999r^7-12408609229234883r^6-1450588717715781r^5-565819193495815r^4-51566640556235r^3-101347461586329r^2-8077814324167r+507764322211$ |
| $d=29$ 的 $w=-\alpha_{\inf}^{\mathrm{cov}}(29)$ | $97556w^7-2179872w^6+204972w^5-94440w^4+6396w^3-17400w^2-236w+117$ |
| $d=8$ 的 $\alpha_{\inf}^{\mathrm{cov}}(8)$ | $2048\alpha^7+14016\alpha^6+4800\alpha^5+1872\alpha^4+768\alpha^3+1440\alpha^2-68\alpha-33$ |

$w$ 的上、下界分别来自有理对偶与严格正定原始证书，各区间宽小于 $2\cdot10^{-18}$。数域复算器在区间内验证恰有一个根，并将区间细化至宽小于 $10^{-120}$ 以判定数域元素的符号。$r$ 的导数为 $(d^2-1)/(d-w)^2>0$，故最优 $r$ 对应最优 $w$。有理分式变换的逆为 $w=(1+dr)/(d+r)$，所以两个根生成同一个七次扩张。上表给出取原始整数系数并规范化首项正号的多项式。

- $r_{\max}^{\mathrm{cov}}(29)\approx 0.0410492294892568353246938310323864$。
- $\alpha_{\inf}^{\mathrm{cov}}(29)\approx -0.0754252244083596817836733466810133$。
- $\alpha_{\inf}^{\mathrm{cov}}(8)\approx -0.1325950819282103952571913134804485$。

[29 维有理夹逼](../outputs/endpoint_bracket_29.json) · [8 维有理夹逼](../outputs/endpoint_bracket_8.json) · [不可约性与变量替换的主控复算](../../master/outputs/endpoint_polynomial_replay.txt)

## 数域原始和对偶验证

由四参数证书得到 $dx-y+z=1$、$y=\theta x$、$w=\theta z$。每个压缩块的矩阵元均为这些变量及 11 个辅助自由系数的有理线性组合。次序与第九阶段精确块生成器一致。对两个孤立根分别在数域中重建这 15 个系数，直接检查六条消元核等式及 21 块的精确合同主元。两维的原始块秩均依次为

$$
(4,3,12,6,1,3,6;;2,1,6,3,0,1,3;;2,0,4,0,0,0,0).
$$

原始可行性成立时，取各块的半正定对偶矩阵 $Y_i$。精确复算证明，在同一数域中其与全部线性块 $M_i$ 的迹配对和恒为

$$
\sum_i\langle Y_i,M_i\rangle
=w_*(dx-y+z)+\mu(t_*x-y)+\nu(t_*z-w)-w.
$$

其中 $t_*$ 为最优原始比率。对任意 $\theta\in(0,1]$，代入归一化与两个比率式，乘正因子 $\theta(d-\theta)$，得到

$$
D(\theta)w
\le \theta\bigl[w_*(d-\theta)+\mu(t_*-\theta)\bigr].
$$

脚本验证 $D$ 在 $[0,1]$ 严格正，并验证把左式中的 $w$ 替换成 $w_*$ 后，其与右式之差精确等于 $\lambda(\theta-t_*)^2$，$\lambda>0$。$\theta=0$ 时 $w=0$。第十阶段的符号分支界将异号分支的负参数幅度限制为零，将双负分支限制为 $1/(d^2-1)$，均低于证书的 $w_*>1/d$。因此给出的根是全域最优。多项式系数识别只产生候选，最优性依赖数域原始与对偶验证。

[8 维精确证书](../outputs/endpoint_exact_8.json) · [29 维精确证书](../outputs/endpoint_exact_29.json) · [独立复算入口](../scripts/endpoint_algebraic_certificate.py)

## 复跑

从 `D:/math/werner_k4` 执行。Conda 是 Python 环境管理器。这里复用已有符号计算环境 `jijin`。

```powershell
$base = 'Y:/miniconda/python.exe'
$python = 'Y:/miniconda/envs/jijin/python.exe'
foreach ($d in 8,29) {
    & $base -B stage11/master/scripts/measure_windows.py --bytes 8589934592 -- $python -B stage12/exact_lean/scripts/endpoint_algebraic_certificate.py "stage12/exact_lean/outputs/endpoint_exact_$d.json"
    & $base -B stage11/master/scripts/measure_windows.py --bytes 8589934592 -- $python -B stage12/exact_lean/scripts/endpoint_bracket.py "stage12/exact_lean/outputs/endpoint_bracket_$d.json"
}
```

候选获得路径为 `endpoint_active_candidates.py`、`endpoint_central_path.py`、`endpoint_central_extrapolate.py --precise`、`endpoint_field_recognition.py` 与 `endpoint_kernel_recognition.py`。复算入口直接读取数域有理系数，整个验证过程使用整数、有理数及其精确多项式余式运算。
