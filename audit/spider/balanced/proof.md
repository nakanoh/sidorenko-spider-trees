# 脚の最初の辺を交互に反転すると、必要な総辺数は脚数の一次式で足りる

[全外向きの場合の第1〜3節](../proof.md) の有限トーナメント、$S,J,A,T,d,s,\rho,g_j,\mu_j$ を使います。$g_j=\mu_j\mathbf1+h_j$ とします。以下は同じ有限版の定理への別の十分条件で、全外向きの条件と独立に選べます。

## 主張

$k\ge4$ 本の脚を正の長さの昇順に並べます。偶数番の脚の中心に接する辺だけを中心向きにし、他はすべて外向きにします。同長の脚は任意の順に並べて構いません。この向きは相手のトーナメントに依存しません。総辺数 $L$ が

- 偶数 $k$ で $L\ge 2k+160$
- 奇数 $k$ で $L\ge 2k+216$

なら、任意の非空有限トーナメントに対し $t(D,G)\le 2^{-L}$ です。特に、脚長がすべて異なるときは $L\ge k(k+1)/2$ なので、偶数の20脚以上、奇数の23脚以上は無条件です。閾値の最適性は問いません。

## 1　道の平均の変動

$s=0$ なら $A\mathbf1=(J-S)\mathbf1=\mathbf1$ から直ちに従います。$0<s\le1/3$ とし、$\lambda=(1-s)^{1/4}$、従って $\rho=\lambda^2$ と置きます。ここでは
$$B=T/\lambda,\quad a_j=\mu_j/\lambda^j,\quad v_j=\lambda^{1-j}h_j.$$
$B$ は反対称で、$\|B\|^2\le (1/2-s)/\sqrt{1-s}\le1/2$ です。$a_0=1,v_0=0$ で
$$v_{j+1}=a_jd+Bv_j,\qquad a_{j+1}=a_j/\lambda-\langle d,v_j\rangle/\lambda^2.$$
前稿の道の平均評価から $0\le a_j\le\lambda^{j-2}$（$j\ge1$）です。従って $M=\sum_{j\ge0}a_j$ は有限であり、$v_j$ も上の漸化式と公比 $1/\sqrt 2$ の幾何級数で絶対総和可能です。

$w=(\sum_j v_j)/M$ とすれば $w=d+Bw$ です。反対称性から $\langle d,w\rangle=\|w\|^2$、$s=\|w\|^2+\|Bw\|^2\le(3/2)\|w\|^2$ です。$a$ の式を総和すると
$$1=M\left(\langle d,w\rangle/\lambda^2-(1-\lambda)/\lambda\right).$$
質量の定数を得るため、ここだけノルム上界を少し精密に使います。$b_0=(1/2-s)/\lambda^2\le(1/2-s)/(1-s)\le(1-s)/2$ なので
$$\langle d,w\rangle/s\ge 1/(1+b_0)\ge 2/3+2s/9.$$
一方 $Q=1+\lambda+\lambda^2+\lambda^3\ge2$ は $\lambda^4\ge2/3$ によります。従って
$$\frac{\lambda(1-\lambda)}{s}-\frac14
=\frac{(1-\lambda)(\lambda^2+2\lambda-1)}{4Q}
\le\frac{s}{2Q^2}\le\frac{s}{8}.$$
ゆえに $\langle d,w\rangle/s-\lambda(1-\lambda)/s\ge 2/3-1/4=5/12$、すなわち $Ms/\lambda^2\le12/5$ です。

$D=\sum_{j\ge0}(a_j-a_{j+1})_+$ とします。個々の減少量は $\langle d,v_j\rangle_+/\lambda^2$ 以下です。$v_j=\sum_{r=0}^{j-1} a_{j-1-r} B^r d$ で、$\langle d,B^r d\rangle$ は奇数冪では零、$r=2t$ で $(-1)^t\|B^td\|^2$ です。正の寄与を持ちうるのは $r=4u$ の項だけで、その内積は $s4^{-u}$ 以下です。非負の上界を総和して
$$ D\le (Ms/\lambda^2)\sum_{u\ge0}4^{-u}\le16/5.$$

## 2　交互符号と正規化

偶数本の先頭の脚をまとめ、奇数本なら最後の1本を後で掛けます。各脚の長さを $j_i+1$、第1辺の向きを外向きなら $\epsilon_i=1$、内向きなら $-1$ とします。正規化された寄与は
$$X_i=\lambda^{1-j_i}(J+\epsilon_i S)g_{j_i}
=\lambda a_{j_i}(1+\epsilon_i d)+\epsilon_i S v_{j_i}.$$
$\lambda a_{j_i}\le1$ は $j_i=0$ では自明、他は前節の上界から従います。核が非負なので $X_i\ge0$ であり、$1+\epsilon_i d\ge0$ です。$1+x\le\exp x$ を使うと先頭の偶数本について
$$\prod_i X_i\le\exp(z),\qquad u=\sum_i\epsilon_i v_{j_i},\qquad z=Su.$$
実際、$\sum_i\epsilon_i=0$ です。

負の添字では $a_j=0$ として $u$ の $B^r d$ の係数を取ると $\sum_i\epsilon_i a_{j_i-1-r}$ です。昇順なので隣り合う2項ずつの差は重なりのない区間を望遠和にしたものです。正方向は下降変動 $D$ で抑えられ、逆方向は全上昇変動で抑えられます。零から始めて最終的に零に収束するので全上昇変動も $D$ です。従って係数の絶対値は $D$ 以下です。

偶数冪同士の和と奇数冪同士の和は反対称性により直交します。それぞれのノルムは $2D\sqrt{s}$ と $\sqrt2D\sqrt{s}$ 以下です。従って $\|u\|\le\sqrt6D\sqrt{s}\le8\sqrt{s}$ です。$S$ の各行の二乗平均は1以下なので $|z|\le8\sqrt{s}$ であり、$Ez=-\langle d,u\rangle\le8s$ です。

## 3　余った1本と最終評価

奇数本なら最後の外向きの寄与を $Y$ とし、偶数本なら $Y=1$ とします。$0\le EY\le1$ です。長さ $\ell\ge2$ なら前稿の $\rho^{2-\ell}g_\ell$ に $(\lambda/\rho)^{2-\ell}\le1$ を掛けたものが $Y$ です。長さ1なら $Y=\lambda(1+d)$ です。いずれも標準偏差は $(5/3)\sqrt{s}$ 以下です。従って
$$E(Yz)\le b s,\qquad b=8\text{（偶数）},\qquad b=8+8\cdot5/3\text{（奇数）}.$$
ここでは共分散の絶対値を標準偏差の積で抑えました。

$R=8\sqrt{s}>0$ として区間 $[-R,R]$ の割線を使うと
$$E(Y e^z)\le \cosh R + b s\,\sinh(R)/R\le \exp((32+b)s).$$
最後は $\sinh R\le R\cosh R$ と $\cosh R\le\exp(R^2/2)$ から従います。前者は差の導関数 $R\sinh R$ が非負、後者は $\exp(-R^2/2)\cosh R$ の導関数が非正であるためです。

各脚の正規化を戻すと、対角を含めた場合の積の上界から
$$2^L t(D,G)\le\lambda^{L-2k}\exp((32+b)s)
\le \exp\big((32+b-(L-2k)/4)s\big)\le1.$$
最初の不等式では本来のトーナメントが持たないループの追加が計数を減らさないことを使い、次は $1-s\le e^{-s}$ を使いました。これで証明が完了します。

## 検証の境界

verify.py は定数の有理不等式と閾値を検算します。crosscheck.py は3本の試験データで全1〜5頂点を調べます。一般論の解析や総和の交換は本文の証明によります。前稿に対して追加で約1,100〜2,300行を想定します。幾何級数による絶対収束、反対称線形作用素、凸性の形式化が主な作業です。
