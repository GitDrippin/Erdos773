# A fixed power saving for Sidon subsets of the squares

*Research manuscript with a Lean 4 proof · 12 December 2026*

## Abstract

Let $F(N)$ be the largest size of a Sidon subset of $\{1^2,\ldots,N^2\}$, with diagonal sums included. We prove that
$$
                         F(N)<N^{1-10^{-120}}
$$
for all sufficiently large $N$. In fact any set of at least this many positive roots in $[1,N]$ contains four distinct roots giving equal sums of two squares. We count configurations obtained by multiplying a common Gaussian integer by a primitive direction and by its conjugate. Two features of this count are important. Large correlation with three bounded inputs forces the remaining input to correlate with one quadratic wave on the entire interval. On products of quadratic waves the configuration average admits a common positive semidefinite approximation. Together these properties allow a projection of the indicator in two different approximation budgets. A prime subfamily gives a positive first moment that survives both projections.

## 1. Statement and plan

Write $I=[1,N]\cap\mathbb Z$ and $\delta=10^{-120}$. We call $S$ Sidon when $a+b=c+d$ with $a,b,c,d\in S$ implies $(a,b)=(c,d)$ or $(a,b)=(d,c)$. Thus $a=b$ is allowed. Let $F(N)$ be the maximum cardinality of such an $S\subseteq\{j^2:j\in I\}$.

**Theorem.** There is an absolute $N_0$ such that $F(N)<N^{1-\delta}$ for every integer $N\ge N_0$.

**Stronger intermediate assertion.** If $N$ is sufficiently large and $A\subseteq I$ has $|A|\ge N^{1-\delta}$, then some four pairwise distinct $x,y,u,v\in A$ satisfy
$$
                           x^2+y^2=u^2+v^2.
$$
This implies the theorem by taking the positive roots of a maximizing set. The two pairs of squares are distinct even if the Sidon requirement is restricted to sums of unequal elements.

The choice $\epsilon=\delta$ disproves the almost-full lower bound quantified in [Erdős problem 773](https://www.erdosproblems.com/773) and its [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/773.lean#L35-L44). Any infinite set of roots with Sidon squares satisfies the same upper bound on each sufficiently long initial segment. The optimal exponent remains undetermined. The lower bound $\gg N^{2/3}$ is attributed to Lefmann and Thiele by [Bosio, Riblet and Tarr, Theorem 1.1](https://arxiv.org/pdf/2607.02728#page=2). The [combinatorial large sieve of Croot, Mao, Pohoata, Sheffer and Yip, Corollary 1.2](https://arxiv.org/pdf/2606.17487#page=3) gives a saving in the exponent of $((\log 2)/2-o(1))/\log\log N$. The improvement here concerns the limit $N\to\infty$. No practical threshold or priority claim is intended.

### The rotation average

Use the real scales $K=N^{1/1000}$, $H=N/K$ and $P=K^2$. Choose independently and uniformly
$$
 \gamma=k+ij\in\Gamma=\{z\in\mathbb Z[i]: K\le |z|<2K,\ \gcd(\Re z,\Im z)=1\},
 \qquad
 \lambda=h+i b_0\in\mathcal L=\{z\in\mathbb Z[i]: |z|\le2H\}.
$$
For $K\ge8$ neither coordinate of $\gamma$ is zero and $k\ne\pm j$. These conditions and enclosing integer boxes are written explicitly in the formal sample. Put
$$
 Z=x+iy=\overline\gamma\lambda,\qquad W=u+iv=\gamma\lambda .
$$
Then $x=kh+jb_0$, $y=kb_0-jh$, $u=kh-jb_0$, $v=kb_0+jh$, and $|Z|^2=|W|^2$. Each label has weight $1/\nu$, where $\nu=|\Gamma||\mathcal L|$. Equal outputs from different labels retain their multiplicities. Write
$$
 T(a,b)=\mathbb E\,a(x)b(y),\qquad
 \Lambda(a,b,c,d)=\mathbb E\,a(x)b(y)c(u)d(v).
$$
Interval functions are always extended by zero. Only when specified will the last argument be a signal on the signed integers. Write $e(t)=\exp(2\pi i t)$ and $\|t\|_{\mathbb T}$ for distance to the nearest integer. Lower-case $n$ also denotes the root bound $N$ in local estimates. Auxiliary symbols in each estimate are local. In particular the radius of the lift disk is $2N/K$, and the incidence argument later uses this full radius in place of $H$.

The probability that the four roots fail to be pairwise distinct is $O(1/H)$. Indeed the six equalities put $\lambda$ on the five lines
$$
 h=0,\qquad b_0=0,\qquad h=b_0,\qquad
 (k+j)h=(k-j)b_0,\qquad(k-j)h=(k+j)b_0.
$$
Each contains $O(H)$ integer points in the disk, which contains $\gg H^2$ points.

### Two estimates used in the proof

Call $f$ small when $\sum_I |f|^2\le N$. A wave is $\cos(px^2+qx+r)$ with arbitrary real coefficients. Let $\mathcal B(M)$ be the closed convex hull of zero and all $M$ times a wave. All interval inputs to the following estimates are real.

**Inverse estimate.** Let $0<b\le10^{-60}$ be fixed. For all sufficiently large $N$, if $a$ is small, $f,c,g$ are bounded by one and $|\Lambda(a,f,c,g)|\ge N^{-b}$, some wave has inner product with $a$ at least $N^{1-10^{48}b}$. Negating $j$ interchanges the pairs. Swapping $h,b_0$ reverses the four slots. Thus the assertion holds in every slot.

**Projection estimate.** Uniformly for $X,Y\ge1$, $a\in\mathcal B(X)$ and $b\in\mathcal B(Y)$, for an absolute $C$ and all sufficiently large $N$,
$$
             \Lambda(a,b,a,b)\ge T(a,b)^2-CN^{-10^{-12}}(XY)^2.
$$

We first deduce the result from these two estimates and elementary moment calculations. Sections Q1–Q8 prove the inverse estimate. Section B constructs a common model and proves the projection estimate. The Q and B labels allow comparison with the accompanying Lean modules.

## 2. Sizes, fibers and first moments

Use any fixed $\eta>0$ and $U=N^{\eta/4}$. For large $N$ all positive integers up to $2N$ have at most $U$ divisors. One elementary proof first uses an exponent $\eta/8$ and the Bernoulli inequality. For $p^e$ the ratio $(1+e)/(p^{\eta/8})^e$ is at most one if $p^{\eta/8}\ge2$, and always at most $1+1/(2^{\eta/8}-1)$. Only a fixed number of small primes contribute the latter factor. Absorb the resulting constant and $2^{\eta/8}$ by taking $N$ sufficiently large.

We need only a lower bound on the joint sample size. The identity $m=\sum_{d\mid m}\varphi(d)$ and $\varphi(d)\mid\varphi(m)$ for $d\mid m$ imply $m\le\tau(m)\varphi(m)$. To see divisibility, factor into prime powers and compare $p^{e-1}(p-1)$ at each positive exponent. Take
$$
 k=\lfloor K\rfloor+1+i,\qquad 0\le i\le\lfloor K/4\rfloor,
 \qquad 0\le j<k,\quad (k,j)=1.
$$
Then $K<k\le11K/8$ once $K\ge8$, so $k^2+j^2<4K^2$. There are at least $K/4$ rows and $\varphi(k)\ge K/U$ choices per row. The lift disk contains the square $[-\lfloor H\rfloor,\lfloor H\rfloor]^2$ with at least $H^2$ points. Hence the joint sample size $\nu$ is at least $N^2/(4U)$.

For positive $r,s\le N$ fixed in opposite slots, the possibilities are
$$
 (x+u,x-u)=(2kh,2jb_0),\qquad (y+v,y-v)=(2kb_0,-2jh).
$$
Swapping the slots reverses only the difference. There are at most $2U$ signed choices for $k\mid(r+s)$. When $r\ne s$, there are at most $2U$ choices for $j\mid(r-s)$. When $r=s$, the difference is zero and only the crude bound $5K$ on possible $j$ is used, including the rounding in the enclosing integer box. In both cases $k\ne0$ by positivity of the sum and $j\ne0$ by the slope restriction. Thus the lift is uniquely determined at each choice of $k,j$. The resulting upper bounds for the multiplicities are $4U^2$ and $10UK$, respectively.

For a normalized mean-square input $h$ and a second arbitrary weight $a$ in opposite slots, bound the other two inputs by one. Each fixed second value $s$ has total absolute first-slot weight at most
$$
 4U^2\sum_r|h(r)|+10UK|h(s)|\le 4U^2N+10UN\le14U^2N
$$
since $\sum|h|\le N$, $|h(s)|\le\sqrt N$ and $K\le\sqrt N$. Therefore the absolute rotation average is at most
$$
 56 U^3\,N^{-1}\sum_s|a(s)|\le N^\eta\,N^{-1}\sum_s|a(s)|
$$
eventually. Substituting the tail of the second input gives the needed uniform truncation cost. No smallness of bias was required at this stage.

Let $P=K^2$, $Q=\lfloor4P\rfloor$, and $\nu=\#\mathrm{sample}$. We have proved $N^2\le4U\nu$ for $K\ge8$ whenever $U$ bounds every divisor count up to $2N$. The surrounding integer boxes also give $\nu\le6561N^2$ since their two side lengths are at most $9K$ and $9N/K$. For each fixed $\eta>0$ one may take $U=N^\eta$ eventually.

### Exact support and primitive representations

The slope $z=(k,j)$ has $m=k^2+j^2$ with $P\le m<4P$. Each coordinate is a unit modulo $m$. The map from a lift to supported coordinates has inverse
$$
 h=(kx-jy)/m,\qquad b_0=(jx+ky)/m .
$$
Divisibility of the first numerator by $m$ implies divisibility of the second by multiplication by $j$ and cancellation modulo $m$. The squared lift length is $(x^2+y^2)/m\le 2(N/K)^2$. The proof checks both the disk and the enclosing integer box. Thus the entire signed contribution of this slope, denoted by $R_z(f,g)$ when the summand is $f(x)g(y)$, is the sum over precisely the pairs with $m\mid kx-jy$. Lean proves this in `exact_lift` and `lattice_formula`.

The bound `norm_card` counts primitive representations without unique factorization. Fix any slope $w=(a,b)$ of norm $m$. Tag each slope $z=(k,j)$ of this norm by $d=\gcd(m,kb-ja)$. We have
$$
 (kb-ja)(kb+ja)=m(b^2-j^2).
$$
Consequently $m\mid d(kb+ja)$ by Bézout. If $z'=(l,i)$ has the same tag, $m$ divides each cross product of one minus factor with the other plus factor. Subtraction gives $m\mid2ab(ki-lj)$. Cancel $ab$ to get $m\mid2\det(z,z')$.

Fix one $z'$ in any nonempty tag class. The identity $\det(z,z')^2+(z\cdot z')^2=m^2$ gives an integer $2\det(z,z')/m$ in $[-2,2]$. This integer and the sign test $z\cdot z'\ge0$ determine both the determinant and dot product, hence $z$. There are at most ten members of a tag class and at most $10\tau(m)$ slopes of norm $m$.

### A finite sieve for the first moment

Let $G_m=\{w\in\mathbb C:w^m=1\}$, $S=\bigcup_{1\le m\le Q}G_m$, $T_f(w)=\sum_{x=1}^N f(x)w^x$. The complete geometric progression gives $\sum_{w\in G_m}w^r$ is $m$ if $m\mid r$ and zero otherwise, including for negative $r$. The exponent maps $w\mapsto w^k$ and $w\mapsto w^{-j}$ are permutations by Bézout. Thus the row satisfies
$$
 m R_z(f,g)=\sum_{w\in G_m}T_f(w^k)T_g(w^{-j}).
$$

For distinct $w,z\in S$, their character columns have inner product bounded in absolute value by $Q^2$. Indeed the ratio has a period at most the product of the two moduli. A complete period cancels, leaving fewer terms than the period. The diagonal is $N$. Hence for any complex coefficients $c$,
$$
 \Big\|\sum_{w\in S}c_w (w^x)_{1\le x\le N}\Big\|_2^2
 \le N\sum |c_w|^2+Q^2\Big(\sum |c_w|\Big)^2
 \le (N+Q^4)\sum |c_w|^2 .
$$
The last step uses $|S|\le Q^2$. Since $Q^4\le N$ eventually, inserting the conjugated transforms as coefficients and applying Cauchy–Schwarz gives
$$
 \sum_{w\in S}|T_f(w)|^2\le 2N^2\qquad(\sum |f|^2\le N).
$$
The proof treats zero energy separately. This finite argument exploits the growth rate of the denominators. It supplies the estimate needed for the two first moments, with no assertion about the larger frequency families in the inverse argument.

### Uniform continuity, either position

Fix $M>0$ with $M|T_f(w)|\le N$ at every unit $w$. For a residual take $M=N^\epsilon$ using a zero quadratic coefficient and the phase that rotates its transform to the positive real axis. For a general input of squared norm at most $N$, take $M=1$ by Cauchy–Schwarz.

A residual at budget $M$ is a small $f$ with $M\langle f,\psi\rangle\le N$ for every wave $\psi$. In particular its linear transforms have the required uniform bound.

For $w\in S$ of exact order $q$, let $c_w$ count slopes whose grid contains $w$. Grouping these slopes by $m/q$ and using the representation count above yields $q c_w\le10UQ$. Also $\sum_{w\in S,\ q\le M}1/q\le M$, since the number of roots of exact order $q$ is at most $q$. Thus
$$
 M c_w |T_f(w)|^2
 \le 10UQ\left(|T_f(w)|^2+\mathbf1_{q\le M}\frac{N^2}{Mq}\right).
$$
Use the first summand for $q>M$, the second for $q\le M$. Write $E_z(f)=\sum_{w\in G_m}|T_f(w)|^2$. Summing the displayed inequality gives $M\sum_z E_z(f)\le120UPN^2$. With nonnegative $s,t$, the row formula and $2xy\le x^2+y^2$ give
$$
 2stP|R_z(f,g)|\le s^2 E_z(f)+t^2 E_z(g).
$$
Take $s^2,t^2$ equal to the corresponding choices of $M$. The normalized average then satisfies $st\,|\mathrm{two}|\le480U^2$. For a residual in either position, $st=N^{\epsilon/2}$. With $U=N^{\epsilon/20}$ the eventual inequality $480N^{\epsilon/10}\le N^{\epsilon/6}$ gives $|\mathrm{two}|\le N^{-\epsilon/3}$. All the thresholds here depend on the fixed $\epsilon$ and are independent of the inputs.

### Lower bound for an indicator

Let $\vartheta_1(x)$ sum $\log p$ over primes $p\le x$ with $p\equiv1\bmod4$. By the prime number theorem in arithmetic progressions for the fixed modulus 4 (the weighted form in Mathlib, see also [Kedlaya, Theorem 4.12](https://kskedlaya.org/ant/chap-primes-in-ap.html)), $\vartheta_1(x)/x\to 1/2$. At $3P$ use the lower bound $1/3$ and at $P$ the upper bound $2/3$. Their difference in logarithmic mass is at least $P/3$. The band $(P,3P]$ therefore contains $r$ such primes with $P\le3r\log N$, since $3P\le N$ eventually. Fermat's two-squares theorem provides one admissible slope for each. Primality forces coprimality of the two coordinates and excludes a zero coordinate. Oddness excludes equal coordinates.

Write $a=|A|$, $T_A=\sum_z R_z(1_A,1_A)$ and $h_A=T_A/\nu=T(1_A,1_A)$. For a chosen slope of prime norm $p$, the zero frequency $w=1$ contributes exactly $a^2$ to the unnormalized formula. The contribution of all other terms in absolute value is bounded by $\sum_{w\in G_p\setminus\{1\}}|T_{1_A}(w)|^2$ by the two permutations and the arithmetic mean inequality. The punctured grids are disjoint since each root has order exactly $p$. All rows are nonnegative. Extending to the full set of slopes and applying the finite sieve only to the error gives
$$
 r a^2\le4P T_A+2N^2,\qquad T_A\le6561N^2 h_A.
$$
Combining with prime supply gives the checked estimate
$$
 h_A\ge\frac{(a/N)^2}{78732\log N}-\frac{N^{-1/500}}{13122}.
$$
Using the upper bound for the sample size on $T_A$ avoids any loss on the negative term. The exact hypotheses $A\subseteq[1,N]$ and $N$ sufficiently large enter the Lean proof explicitly.

## 3. Deduction of the theorem

Put $L=N^\delta$, $E=L^{-100}$ and
$$
       M_1=N^{10^{-66}},\qquad M_2=N^{10^{-14}} .
$$
Let $A$ satisfy the size hypothesis, and put $f=1_A$. The last indicator estimate gives $T(f,f)\ge L^{-3}$ eventually, since $L$ dominates every fixed multiple of $\log N$ and $N^{-1/500}=o(L^{-3})$.

For any small $f$, let $g$ be its nearest point in $\mathcal B(M)$. Convexity gives $\langle f-g,u-g\rangle\le0$ for every $u$ in this closed convex set. At zero it gives $\langle f-g,g\rangle\ge0$. Consequently both $g$ and $f-g$ are small, and $\langle f-g,g\rangle\le N$. Testing $u=M\psi$ proves that $f-g$ is a residual at budget $M$. Also $|g|\le M$ coordinatewise. Take $a,b$ to be the two projections of the same $f$ at budgets $M_1,M_2$. By the two continuity bounds
$$
                         T(a,b)\ge L^{-3}-2E.
$$

We spell out the replacement of inputs in $\Lambda$. Suppose one slot is a residual at $N^\epsilon$, the opposite slot is small, and both remaining slots are bounded by $N^e$. Opposite means $x,u$ or $y,v$. Choose a parameter $\beta$ in the range of the inverse estimate with $10^{48}\beta<\epsilon$. With all three other entries bounded by one, the correlation has magnitude at most $N^{-\beta}$, since the inverse conclusion would violate the residual inequality. Cut the opposite input at $N^{\beta/2}$ by setting larger values to zero in absolute value. The discarded $\ell^1$ mass is at most $N^{1-\beta/2}$. After rescaling, the opposite-slot estimate of Section 2 with $\eta=\beta/8$ bounds the entire expression by
$$
 N^{2e}\big(N^{\beta/2}N^{-\beta}+N^{\beta/8}N^{-\beta/2}\big)
 \le 2N^{2e-3\beta/8}.
$$
Use successively
$$
 (\epsilon,\beta,e)=(10^{-66},10^{-116},0),\qquad
 (10^{-14},10^{-64},10^{-66}).
$$
Both satisfy the inverse constraint and $2e-3\beta/8<-100\delta$. Replace $x,u$ by $a$ in that order, then $y,v$ by $b$ in that order. The opposite input is small at each step and the loss per step is at most $E$ for large $N$.

The projection error is at most $E$ since $10^{-12}-2(10^{-66}+10^{-14})>100\delta$. We obtain
$$
 \Lambda(f,f,f,f)\ge\Lambda(a,b,a,b)-4E
             \ge(L^{-3}-2E)^2-5E>E
$$
when $L\ge2$. Yet the probability of repeats is at most $E$ eventually. This proves the four-distinct-roots assertion once the inverse and projection estimates are established.

## Q1. Signed completion and the retained test

After the symmetry reduction, let $a$ be the small input in position $x$, let $f,c,g$ be bounded by one on the interval in positions $y,u,v$ respectively, and assume
$$
 |\Lambda(a,f,c,g)|\ \ge D^{-1}, \qquad D=N^b,\quad 0<b\le10^{-60}.
$$
The initial three factors always use integer zero extensions. The signed completion and the mixed average, for arbitrary real $w$ on the integers, are
$$
 C(r)=N\,\mathbb E\,1_{v=r}a(x)f(y)c(u), \qquad
 \mathcal T(a,f,c,w)=\mathbb E\, a(x)f(y)c(u)w(v).
$$
The first two supports imply $v^2\le x^2+y^2\le 2N^2$. Consequently $C$ vanishes outside $[-2N,2N]$. Finite regrouping gives
$$
 N \mathcal T(a,f,c,w)=\sum_{r=-2N}^{2N} C(r)w(r).
$$
In particular $\Lambda(a,f,c,g)$ uses only the positive part of this sum, while $\mathcal T(a,f,c,C)$ uses both signs. Cauchy–Schwarz with $\sum |g|^2\le N$ gives $\mathcal T(a,f,c,C)\ge D^{-2}$.

### A second divisor argument

We need a signed version of the divisor argument with a different pair of slots. It needs $x$ and $v$ together, and $v$ may be zero or negative. Write $U=N^{b/4}$ for a temporary divisor bound in this paragraph. Eventually all positive integers up to $4N$ have at most $U$ positive divisors. For fixed $x\in[1,N]$ and $r=v$ in the support window,
$$
 x+r=(k+j)(h+b_0),\qquad
 x-r=(k-j)(h-b_0).
$$
For $x\ne\pm r$ there are at most $4U^2$ signed divisor pairs. Each determines $k,j$ and at most one lift, since neither $k+j$ nor $k-j$ is zero. For either exceptional equality the fixed-slope lift is still unique. There are at most $(9K)^2$ slopes. Even bounding each exception separately costs at most $81N$ after weighting by $|a(x)|$, since $K^2\sqrt N\le N$. The ordinary terms cost at most $4U^2 N$ by Cauchy–Schwarz. The whole fiber thus has total weight at most $166U^2 N$. Using the proved sample size lower bound $N^2/(4U)$ yields
$$
 \sup_{r\in\mathbb Z}|C(r)|\le664 U^3\le D
$$
eventually, uniformly over all the inputs. No application of the varying-grid estimate is needed here.

### The bounded test

Put $a_0=a1_{|a|\le D^6}$. Then $\sum |a-a_0|\le N/D^6$. The opposite-slot estimate on $u,x$, keeping $c$ in the mean-square slot and bounding $C$ in supremum, costs at most $56U^3 D/D^6\le D^{-4}$. This is sufficient in place of any finer tail estimate. For $D\ge 2$ it follows that
$$
 \mathcal T(a_0/D^6,f,c,C/D)\ge (D^{-2}-D^{-4})/D^7\ge D^{-10}.
$$
All four factors in this last test are bounded by one, and the first three are supported on the interval. It is the original $a$ that defines $C$. Replacing $a$ throughout by $a_0$ could lose the much smaller bias required at the end.

### Cyclic duality with the actual normalization

Use $M=100N$, $w=C/D$, and let $[r]_M$ be the unique representative in $[-50N,50N)$. For each integer $0\le s<M$ and complex $M$th root $z$, set
$$
 c_s(z)=M^{-1}\sum_{r=-2N}^{2N} w(r) w([r+s]_M)\,z^r.
$$
The summation window retains the entire first factor. It lies in one complete residue interval, and the shifted second argument is reduced cyclically. Enumerating the roots with $z=e(-j/M)$ gives the negative Fourier sign. The conjugate convention would permute the complete frequency list. Orthogonality on this window uses that $|r-r'|\le4N<M$. Summing the squared coefficient norms gives at most one for every shift, including zero.

In this relative normalization the cube estimate needed at $Y=D^{10}$ is
$$
 \mathcal T(a_0/D^6,f,c,w)\ge D^{-10}
 \quad\Longrightarrow\quad
 M^{-1}\sum_s\sum_{z^M=1}|c_s(z)|^4\ge N^{-8\cdot10^9 b}.
$$
The right hand side is the eighth power of the Q3 lower bound. Section Q3 proves this implication, called CubeGoal.

Retain $|c_s(z)|\ge t=N^{-10^{11}b}$, so $t$ is the reciprocal tenth power of $D^{10^{10}}$. Per shift the retained list has size at most $t^{-2}$, total cubed magnitudes at most one and omitted fourth powers totaling at most $t^2$. Denote the retained fourth-power mean by $J$. Define
$$
 W(r)=M^{-1}\sum_s\ \sum_{z\ {\rm retained}}
   w([r+s]_M)\,\Re(z^r\overline{c_s(z)}) |c_s(z)|^2.
$$
Then $\sum_r w(r)W(r)=M J$ on the signed window, by the coefficient definition. Therefore
$$
 \mathcal T(a,f,c,W)=100 D J.
$$
Both the factor of 100 and the single power of $D$ come from the two different normalizations and the identity $C=Dw$. The real part is legitimate here since the three interval functions are real. In the sign convention $z=e(-j/M)$ its real character factor equals $\Re(e(jr/M)c_s(z))$. The recovery proof may use the complex expression before taking the real part. A lower bound on its real part gives the same lower bound on its modulus.

Put $J_0=N^{-10^{10}b}$. Eventually $2t^2\le J_0\le N^{-8\cdot10^9 b}$. Thus the cube conclusion implies $2J\ge J_0$ and $\mathcal T(a,f,c,W)\ge J_0$.

The recovery statement used here is the following. For the original small $a$, the two bounded inputs $f,c$, the indicated completion and $w$, assume the displayed support, pointwise and list bounds, and $\mathcal T(a,f,c,W)\ge J_0$. Then some wave has inner product at least $N^{1-10^{48}b}$ with $a$. Q4–Q8 establish this statement. Together with Q3 and the two exact symmetries this proves the inverse estimate. In particular the change from $a$ to $a_0$ was confined to the bounded test.

## Q2. Translated Fourier grids

A double interval gives a nonnegative kernel for this estimate, which will be used both in Q3 and in Q4. The shifts of the grids may be chosen adversarially after the function is fixed. It matters that only **one translate per label** enters the sum. A uniform inequality for all such choices implies the estimate for a maximum at each label, by continuity and compactness or by approximation. The same bound controls every member of a subcollection, as long as the normalization remains the size of the full label set.

### Formulation

For an integer $n\ge1$ and real bounds $B,F,G,Y\ge0$, let $I_k=[-kn,kn]\cap\mathbb Z$. Use $e$ for any complex number of modulus one when it is an argument of a transform. Write
$$
 S(e)=\frac1n\sum_{r\in I_2}w(r)e^r,\qquad
 \sum_{r\in I_2}|w(r)|^2\le nY^2,\qquad \sup |S|\le B.
$$
Values outside $I_2$ are ignored. For a label $i$ take a positive integer $m_i$, a unit $u_i$, the complete grid $\mu_{m_i}$ of complex roots of unity of order dividing $m_i$ and
$$
 E_i=\sum_{\xi\in\mu_{m_i}}|S(u_i\xi)|^2.
$$
Suppose that $m_im_j\le n$ for every pair, including the diagonal, and for each fixed label at most a fraction $F$ of labels $j$ have $\gcd(m_i,m_j)>G$. For $s$ labels the finite estimate proved below is
$$
 \left(\sum_i E_i\right)^2
 \le s^2Y^2\left(91B^2 G+91^2Y^2 F\right).
$$
This formulation includes the empty label set without a division.

### Nonnegative kernel

Use the Gram form
$$
 [v,h]=\sum_{x,y\in I_3}v(x-y)\overline{h(x-y)}.
$$
For unit complex $u,v$ the Gram entry of the two characters is
$$
 K_n(u,v)=\left|\sum_{x\in I_3}u^x\overline{v^x}\right|^2\ge0 .
$$
The same expression without the difference smoothing can have either sign. For $md\le n$, sum $K_n(u\xi,v\eta)$ over $\xi\in\mu_m,\eta\in\mu_d$. Orthogonality on each complete grid forces $m,d$ to divide $x-y$, leaving a term of magnitude $md$ when both divide. Put $L=\operatorname{lcm}(m,d)$. At a fixed $x$ there are at most $2\lfloor6n/L\rfloor+1$ possible $y$, by recording $(x-y)/L$. Since $L\le n$ and $md=L\gcd(m,d)$, the total is at most $7n\cdot13n\gcd(m,d)$. In particular the sum with one argument fixed and the other varying over one translated grid is at most $91n^2$.

### Duality and exceptional pairs

For a label let
$$
 v_i(r)=\sum_{\xi\in\mu_{m_i}}\overline{S(u_i\xi)}(u_i\xi)^r.
$$
Then $\sum_{r\in I_2}w(r)v_i(r)=nE_i$. Also $n\sum_{r\in I_2}|v(r)|^2\le[v,v]$ for any $v$, by taking $y\in I_1$ and $x=r+y$. Applying Cauchy–Schwarz to that identity for any sum of labels gives
$$
 n^2(\textstyle\sum E_i)^2\le Y^2[\textstyle\sum v_i,\sum v_i].
$$
For a single label the Gram expansion, the row bound, symmetry and $2|a||b|\le |a|^2+|b|^2$ give $[v_i,v_i]\le91n^2E_i$. The preceding inequality gives $E_i\le91Y^2$ even when $E_i=0$. Thus for any pair $|[v_i,v_j]|\le91^2n^2Y^2$, by the arithmetic mean of the two diagonal bounds. For a good pair, however, use $B$ for both coefficients and use the nonnegative kernel sum directly. It gives $|[v_i,v_j]|\le91n^2 B^2G$. Summing the two bounds proves the finite estimate. This charges repeated labels safely even if their entire two packets coincide.

Take $Y\ge20000$, $B=Y^{-10^6}$, $G=Y^{4000}$ and $F=Y^{-500}$. Each of the two terms in $Y^2(91B^2G+91^2Y^2 F)$ is at most $Y^{-200}/2$. Thus $\sum E_i\le sY^{-100}$, sufficient for the desired mean of the square roots by Cauchy–Schwarz.

### Arithmetic of the rotation law

For any fixed $a>0$ let $Y=n^a$. Eventually the ordinary divisor count of every positive integer through $2n$ is at most $Y$, $K=n^{1/1000}\ge8$, $Y\ge20000$ and $Q^8\le n$ for $Q=\lfloor4K^2\rfloor$. Put $S=\#\Gamma$ for the full primitive slope count. The lower bound $K^2\le4YS$ from Section 2 suffices. Every elementary order $f=|2kj|,|k^2-j^2|$ or $k^2+j^2$ is positive and at most $Q$. Each value occurs at most $10Y^2$ times. For the product and the difference use the injective signed factor pairs $(2k,j)$ and $(k-j,k+j)$. The norm multiplicity follows from the primitive representation lemma in the base module.

For a positive $M\le n$, group by the gcd with $M$. For each divisor $d$ of $M$ the number of slopes with $d\mid f$ is at most $10Y^2 Q/d$. Consequently
$$
 \sum_{\gamma\in\Gamma}\gcd(M,f(\gamma))
 \le 10Y^3 Q\le 160Y^4 S .
$$
Also at most $40Y^3S/T$ slopes have $Tf<K^2$ for $T>0$. These statements do not require independence of any two functions on the same slope.

For two elementary factors $f,g$ on one slope, a gcd exceeding $T^2$ between $M$ and $fg$ forces one of the individual gcds to exceed $T$, since $\gcd(M,fg)\le\gcd(M,f)\gcd(M,g)$. Thus there are at most $320Y^4 S/T$ exceptions. For two such pairs on two independently sampled slopes, a gcd exceeding $T^4$ costs at most $640Y^4 S^2/T$. Choose $T=Y^{1000}$ in this last case. For orders dividing a single product $fg$ use $T=Y^{2000}$ instead. The hypotheses on $F,G$ now hold in both applications, including if an order is divided by 2. Every product of two orders is at most $Q^8$.

For the exclusions in Q3 itself set $Y$ to **that section's** unit. Using $T=Y^{50}$ for each small determinant, for the gcd of the two differences, and bounding the gcd of the two products against $Y^{200}$ gives at most $640Y^4 S^2/Y^{50}\le S^2/Y^{40}$ bad pairs in total. This last bound uses the product against a fixed order and $T=Y^{100}$ for that pair of products. The contraction below uses the product gcd directly.

## Q3. The bounded cube estimate

This section proves the assertion formalized as **IndependentPowerAudit.Cube.cube_goal**. All functions in the assertion are real. The Fourier calculations use complex numbers.

### Statement and notation

Write $N$ for a positive integer, $I=\{1,\ldots,N\}$, $B_R=\{j\in\mathbb Z:|j|\le R\}$, and
$$
 K=N^{1/1000},\qquad H=N^{999/1000},\qquad P=K^2,\qquad KH=N.
$$
The slope set $\Gamma$ consists of the primitive integer vectors $z=(k,j)$ with $K^2\le k^2+j^2<4K^2$, $j\ne0$ and $k\ne\pm j$. The lift set $\mathcal L$ consists of integer vectors $\lambda=(h,b_0)$ of Euclidean length at most $2H$. The extra coordinate boxes in the Lean definitions of these sets do not remove any points of the indicated disks. For a fixed slope put
$$
 x=kh+jb_0,\quad y=kb_0-jh,\quad u=kh-jb_0,\quad v=kb_0+jh,
 \qquad R=k^2-j^2,\quad D=2kj,\quad E=k^2+j^2.
$$
Thus $x^2+y^2=u^2+v^2=E\|\lambda\|^2$. Denote the four linear forms by $L_1,L_2,L_3,L_4$ in this order. Extend the three inputs $a,f,c$ by zero outside $I$, and write
$$
 \Lambda(a,f,c,w)=\mathbb E_{z\in\Gamma,\,\lambda\in\mathcal L}
    a(x)f(y)c(u)w(v).
$$
All means use the uniform counting measure unless other weights are specified.

Let $\mathcal G_m=\{z\in\mathbb C:z^m=1\}$ for $m>0$. For the fourth input, put $M=100N$ and identify residues modulo $M$ with the interval $[-50N,50N)$. Write $[r]$ for the representative. Define
$$
 c_w(s,z)=M^{-1}\sum_{r\in B_{2N}}w(r)w([r+s])z^r,\qquad
 \mathcal U(w)=M^{-1}\sum_{s=0}^{M-1}\sum_{z\in\mathcal G_M}|c_w(s,z)|^4.
$$
This is the eighth power of the cyclic $U^3$ norm in the normalization used here. For each fixed $0<b\le10^{-60}$ and all sufficiently large $N$, if $|a|,|f|,|c|,|w|\le1$, $w$ vanishes outside $B_{2N}$, and $|\Lambda|\ge N^{-10b}$, then
$$
                     \mathcal U(w)\ \ge\ N^{-8\cdot10^9 b}.                  \tag{Q3}
$$
The lower threshold for $N$ is uniform over the functions.

For a complex function $g$ supported in $B_{2N}$ use the normalized polynomial and the translated energy
$$
 S_g(\zeta)=N^{-1}\sum_{r\in B_{2N}} g(r)\zeta^r,\qquad
 \mathcal E_m(g,\theta)=\sum_{\xi\in\mathcal G_m}|S_g(\theta\xi)|^2.
$$
We use the proved Q2 estimates with the following parameters. Put $Y=N^{10b}$ and $Q=Y^{20}$. Write a prime to denote the second slope. For $p=(z,z')\in\Gamma^2$ put $k_p=|D|E\,|D'|E'$. We have $0<k_p\le N$ eventually, by the size of the slopes, primitivity, and $K\ge8$. For instance $k=0$ would force $|j|=1$ by primitivity. The following two estimates hold simultaneously for sufficiently large $N$.

1. All but at most $|\Gamma|^2/Y^{40}$ pairs satisfy
$$
 \min(|R|,|R'|,|D|,|D'|)\ge P/Y^{50},\quad
 \gcd(|R|,|R'|)\le Y^{50},\quad
 \gcd(|D|E,|D'|E')\le Y^{200}.
$$
Call these pairs good.
2. If $\sum|g|^2\le NQ^2$ and $\sup_{|\zeta|=1}|S_g(\zeta)|\le Q^{-10^6}$, then
$$
 \mathbb E_{p\in\Gamma^2}\mathcal E_{k_p}(g,\theta_p)\le Q^{-100}
$$
for every choice of unit complex numbers $\theta_p$.

These are the slope and packet theorems **Packet.good_eventually** and **Packet.cube_packet_eventually**. In particular the second assertion concerns one fixed function $g$ over the entire slope-pair space.

### A box inequality on the actual sample

We first record a counting observation. Suppose that the coordinate map $p\mapsto(X(p),Z(p))\in\mathbb Z^2$ is injective on a finite set, $aX+bZ=r$ there, $a\ne0$, and $|Z|\le T$. Put $g=\gcd(a,b)$. If $2Tg\le |a|A$ with $A\ge0$, the set has size at most $2A+1$. Indeed, if it is nonempty, subtract a fixed point, use $aA_0+bB_0=g$, and put $q=A_0\Delta Z-B_0\Delta X$. Then $aq=g\Delta Z$, so $|q|\le A$. Equality of $q$ forces equality of both coordinates. This argument applies to signed coefficients.

For each $z$ one of $|k|,|j|$ is at least $K/2$. Apply the observation to the fibers of $v$ in $\mathcal L$ with $T=2H$, $g=1$ and $A=8H/K$. The fiber size is at most $17H/K\le17|\mathcal L|/N$, using $H\ge K$ and $|\mathcal L|\ge H^2$. The latter follows from the contained square $B_H^2$. Also $v\in B_{8N}$ on all lifts.

Choose $L=\lfloor N/(100P)\rfloor$. For sufficiently large $N$,
$$
 0<L,\qquad P\le L,\qquad 100PL\le N\le200PL.
$$
Write $[L]_0=\{0,\ldots,L-1\}$ and introduce the translate
$$
 m(i,j_0,k_0)=(-ji+kj_0+jk_0,\ ki+jj_0+kk_0),\qquad i,j_0,k_0\in[L]_0.
$$
The form $x$ on the translated lift is independent of $i$, $y$ is independent of $j_0$, and $u$ is independent of $k_0$. The fourth form is $v+Ri+Dj_0+Ek_0$. Each component of $m$ has absolute value at most $6KL\le H/4$. A nonzero original summand forces $x,y\in I$, hence $\|\lambda\|^2\le2H^2$. Both $\lambda$ and $\lambda-m$ then lie in $\mathcal L$, since
$$
 2\|\lambda-m\|^2\le3\|\lambda\|^2+6\|m\|^2,\qquad \|m\|^2\le H^2/4.
$$
Consequently the lift sum at fixed slope is unchanged when every summand is evaluated at $\lambda+m$. This justifies averaging over the three translate parameters without any boundary correction.

For independent uniform variables $i,j_0,k_0$ and a real function $F(i,j_0,k_0)$ define the box average by taking two independent copies of each variable and averaging the product of $F$ over all eight corners. If factors $A,B,C$ are one-bounded and respectively omit $i,j_0,k_0$, then
$$
 \big(\mathbb E A B C F\big)^8\le
 \mathbb E\prod_{\epsilon,\eta,\nu\in\{1,2\}} F(i_\epsilon,j_\eta,k_\nu).
$$
For the first step apply Cauchy–Schwarz to the mean in $(j_0,k_0)$ after factoring out $A$. Expanding the remaining square doubles $i$. The copies of $B$ still omit $j_0$, and the copies of $C$ still omit $k_0$. Repeat with $B$, then $C$. The box average is nonnegative by taking $A=B=C=1$.

Let $B_z(r)$ be this average for $F=w(r+Ri+Dj_0+Ek_0)$. Jensen's inequality in slopes and lifts followed by the fiber bound gives
$$
 \Lambda^8\le 17\,\mathbb E_z N^{-1}\sum_{r\in B_{8N}} B_z(r).
$$
Nonnegativity is used here before extending the sum over the fourth coordinate.

### The paired correlation

Use independent differences of two elements of $[L]_0$, retaining their actual triangular distribution. Set
$$
 s=R(i_1-i_2),\qquad d=D(j_1-j_2),\qquad e=E(k_1-k_2),
 \qquad g_s(x)=w(x)w(x+s).
$$
Define
$$
 O_{D,E}g(x)=\mathbb E_{d,e}\ g(x+d)g(x+e)g(x+d+e),\qquad
 F_{z,s}(x)=w(x+s)O_{D,E}g_s(x).
$$
The box sum at fixed slope equals
$$
 N^{-1}\sum_{x\in B_{3N}} w(x)\,\mathbb E_s F_{z,s}(x)
$$
after including the original factor $1/N$. To see this, for each draw shift the base by $Ri_2+Dj_2+Ek_2$. Its absolute value is at most $3N$. The new product contains $w(x)$, so every nonzero term has $x\in B_{2N}$ and its old base belongs to $B_{8N}$. The three other pairs of factors are $g_s$ at the three displayed translates.

For two independent copies, with $s$ from $z$ and $t$ from $z'$, put
$$
 J(p,s,t)=N^{-1}\sum_{x\in B_{3N}} F_{z,s}(x)F_{z',t}(x).
$$
We have $|J|\le 7$. Cauchy–Schwarz in $x$ gives $\Lambda^{16}\le17^2\cdot7\,\mathbb E J$ using $\sum_{B_{3N}} w^2\le7N$. Squaring and applying Cauchy–Schwarz again yields
$$
 \Lambda^{32}\le (17^2\cdot7)^2\,\mathbb E_{p,s,t} J(p,s,t)^2.           \tag{Q3.1}
$$

### A Fourier contraction for two slopes

Two elementary subgroup estimates will be useful. On $\mathcal G_m$ suppose nonnegative functions $F,G$ are invariant under multiplication by $\mathcal G_d,\mathcal G_e$ respectively, where $d,e\mid m$. Then
$$
 \operatorname{lcm}(d,e)\sum_x F(x)G(x)\le\sum_x F(x)\sum_y G(y).       \tag{Q3.2}
$$
Indeed $\sum_x F(x)G(ux)$ is invariant in $u$ under both subgroups, by translation in $x$ for the first one. Together they generate the subgroup of order $\operatorname{lcm}(d,e)$, as follows by Bézout. Sum over this subgroup and use nonnegativity to enlarge to $\mathcal G_m$. The same invariance argument shows that a nonnegative measure invariant under the two subgroups can be integrated against a test function by averaging that function over their generated subgroup first.

Fix $p$ and take $m=k_p(\lfloor10N/k_p\rfloor+1)$, so $10N<m\le11N$. All frequency variables in this calculation lie in $\mathcal G_m$. Put $S=m/L$, $J_0=\operatorname{lcm}(|D|,E)$ and $J_0'=\operatorname{lcm}(|D'|,E')$. For either signed direction $a\in\{D,E\}$ define
$$
 K_a(\zeta)=\left|L^{-1}\sum_{i\in[L]_0}\zeta^{ai}\right|^2.
$$
This is the characteristic function of the corresponding difference draw. It is nonnegative, invariant under $\mathcal G_{|a|}$, and has total mass $S$ by orthogonality, since $0<|a|$ and $|a|L\le N<m$.

For real $g=g_s$ set $\widehat g(\zeta)=m^{-1}\sum_{x\in B_{2N}}g(x)\zeta^{-x}$ and $U=|\widehat g|$. Orthogonality gives $\sum U^2\le1$ and inversion throughout $B_{5N}$. On $B_{3N}$ all three translates in $O_{D,E}$ therefore admit this inversion. Expanding, the frequency indexed by $p_1=(c_0,a_0,b_0)$ is $\nu(p_1)=c_0 a_0 b_0$, and its coefficient has magnitude
$$
 X(p_1)=W(p_1)U(c_0)U(a_0)U(b_0),\qquad
 W(p_1)=K_D(a_0c_0)K_E(b_0c_0).
$$
Factor $X^2=A B$ with
$$
 A=W U(a_0)^2 U(b_0)^2,\qquad B=W U(c_0)^2.
$$
Summing over the three indices, we have $J_0\sum A\le S^2$ by (Q3.2) applied at fixed $a_0,b_0$ to the sum over $c_0$. Direct summation over $a_0,b_0$ gives $\sum B\le S^2$. The measure assigning mass $B(p_1)$ to $\nu(p_1)$ is invariant under $\mathcal G_{J_0}$. This follows by translating $a_0$ by a $|D|$-th root and $b_0$ by an $E$-th root, independently. The analogous primed facts hold for $g_t$ at the second slope.

In $J$ change variables to $r=x+t$. Since $|t|\le N$ and $w(r)$ vanishes outside $B_{2N}$, the base factor becomes $g_{s-t}(r)$ with all its support included. Inserting the two expansions and discarding unit phases bounds $|J|$ by
$$
 \sum_{p_1,p_2} X(p_1)X'(p_2)
       \left| S_{g_{s-t}}(\nu(p_1)\nu(p_2))\right|.
$$
Cauchy–Schwarz with the above factorization bounds the square by $\sum A\sum A'$ times the sum of $|S_{g_{s-t}}|^2$ against the product-frequency measure with weights $BB'$. That measure has total mass at most $S^4$ and is invariant under the subgroup of order $J_*=\operatorname{lcm}(J_0,J_0')$. Averaging first over that subgroup and using $J_*\mid k_p$ gives
$$
 J_0 J_0' J_*\,J^2
 \le (m/L)^8\ \max_{\theta\in\mathcal G_m}\mathcal E_{k_p}(g_{s-t},\theta).
                                                                         \tag{Q3.3}
$$
This is the finite contraction in **Cube.paired_packet**.

On good pairs $\gcd(|D|,E)\le2$ by primitivity, so $P^2\le J_0Y^{51}$ and similarly for $J_0'$. Their common divisor is at most $Y^{200}$ by divisibility. Thus $P^8\le J_0J_0'J_*Y^{404}$. Also $m/L\le2200P\le YP$. In particular
$$
 J^2\le Y^{412}\ \max_{\theta\in\mathcal G_m}\mathcal E_{k_p}(g_{s-t},\theta).
$$

### Exceptional shifts and the final powers

For a good pair fix the first index in each of the two difference draws defining $s,t$. As the remaining indices vary, $s-t=y$ is a line with coefficients $R,-R'$ up to sign. The counting observation with $T=L$ and $A=2Y^{100}L/P$ bounds its fiber by $2A+1$. Since $P\le L$ and $N\le200PL$, division by $L^2$ gives probability at most $Y^{101}/N$ for each integer $y$. Both $|s|,|t|\le N/2$, so $y\in B_N$.

Define for every pair and shift
$$
 B(p,y)=\min\{49,\ Y^{412}\max_{\theta\in\mathcal G_m}
                  \mathcal E_{k_p}(g_y,\theta)\}.
$$
On pairs where the parameters degenerate one may take $B=49$. For sufficiently large $N$ all slopes have nonzero determinants, so the displayed definition applies to every pair. Separating the exceptional pairs and enlarging the nonnegative sum to all pairs after bounding the conditional mass gives
$$
 \mathbb E J^2\le 49Y^{-40}
       +\frac{Y^{101}}N\sum_{y\in B_N}\mathbb E_p B(p,y).              \tag{Q3.4}
$$

We record an elementary sampling inequality. For $A(\zeta)=\sum_{r\in B_L}a_r\zeta^r$ and $m>4L$, every unit $\theta$ satisfies
$$
 |A(\theta)|^4\le\sum_{\xi\in\mathcal G_m}|A(\xi)|^4.
$$
Indeed $A^2$ is supported on frequencies in $B_{2L}$. Reproduce its value at $\theta$ from the $m$ samples with kernel $\sum_{r\in B_{2L}}\theta^r\overline{\xi^r}$, normalized by $1/m$. Cauchy–Schwarz and orthogonality give the factor $(4L+1)/m\le1$.

Write $C_y=\sum_{\zeta\in\mathcal G_M}|c_w(y\bmod M,\zeta)|^4$. For $y\in B_N$ the shift on the support of $w$ agrees with the signed shift on the integers. The residues of these $y$ are distinct. Applying the last inequality with $L=2N$, $m=M$ gives
$$
 \sup_{|\zeta|=1}|S_{g_y}(\zeta)|^4\le100^4 C_y,
 \qquad \sum_{y\in B_N}C_y\le100N\,\mathcal U(w).
$$
Let $T=Q^{10^6}$. If the supremum of $|S_{g_y}|$ is at most $1/T$, estimate 2 applies since $\sum|g_y|^2\le5N$. The maximizing translates exist on the finite grids. Otherwise $1\le100^4 T^4 C_y$. In both cases
$$
 \mathbb E_p B(p,y)\le Y^{412}/Q^{100}+49\cdot100^4 T^4 C_y.
$$
Inserting this in (Q3.4) gives
$$
 \mathbb E J^2\le 49Y^{-40}+3Y^{513}/Q^{100}
            +49\cdot100^5 Y^{101}T^4\mathcal U(w).
$$
If $\mathcal U(w)\le N^{-8\cdot10^9 b}$, then $Y^{141}T^4\mathcal U(w)\le1$, while $Y^{553}\le Q^{100}$. For $Y\ge10^{20}$, (Q3.1) implies
$$
 \Lambda^{32}\le(17^2\cdot7)^2(49+3+49\cdot100^5)Y^{-40}<Y^{-32}.
$$
This contradicts $|\Lambda|\ge1/Y$ and proves (Q3).

## Q4. Translation and simultaneous replacement

Use the notation of Q3 for $N$, $I$, $K$, $H$, $P$, the slopes $\Gamma$, the lifts $\mathcal L$, the coordinates $x,y,u,v$, their signed determinants $R,D,E$, and the Fourier grids $\mathcal G_m$. In this section the symbol $D$ always refers to $2kj$. Put $M=100N$, $e(\theta)=\exp(2\pi i\theta)$ and $\theta_p=\arg(p)/(2\pi)$ for a unit complex number $p$. Write $\|\alpha\|_{\mathbb T}=\min_{a\in\mathbb Z}|\alpha-a|$.

### Precise input and output

Fix $0<b\le10^{-60}$ and set
$$
 U=N^{10^{10}b},\qquad Q_0=N^{10^{20}b}=U^{10^{10}},\qquad
 t=N^{-10^{11}b}=U^{-10},\qquad \tau=U^{-10^8}.
$$
Assume $N$ sufficiently large in terms of $b$. The three real inputs $f_1,f_2,f_3$ vanish outside $I$ and satisfy
$$
 \sum_x |f_1(x)|^2\le N,\qquad |f_2|,|f_3|\le1.
$$
The real fourth signal $w$ vanishes outside $B_{2N}$ and satisfies $|w|\le1$. Write $c_w(i,p)$ for the cyclic derivative coefficient in Q3 and define
$$
 \mathcal P_i=\{p\in\mathcal G_M:|c_w(i,p)|\ge t\},\quad
 a_i(p)=\overline{c_w(i,p)}\,|c_w(i,p)|^2,\quad
 T_i(v)=\sum_{p\in\mathcal P_i}a_i(p)p^v.
$$
We assume $\sum_{p\in\mathcal P_i}|a_i(p)|\le1$ for every $i$. For a signed shift the list uses its residue modulo $M$. Define the real dual function
$$
 \mathcal D(v)=M^{-1}\sum_{i=0}^{M-1}w([v+i])\operatorname{Re}T_i(v).
$$
The input lower bound is $\Lambda(f_1,f_2,f_3,\mathcal D)\ge U^{-1}$. In the application $w$ is the bounded normalized completion. The present argument uses only the displayed hypotheses.

For any finitely supported signal $F$ define its unnormalized integer ambiguity transform by
$$
 \mathcal A_F(s,p)=\sum_{r\in\mathbb Z} F(r+s)\overline{F(r)}p^{-r}.
$$
There are at least $PH^4/Q_0$ distinct triples $(z,\mu',d)$ with $z\in\Gamma$ and $\mu',d\in B_{1000H}^2$ having the following properties. Write $\mu=\mu'+d$, $m=L_4(\mu)$, $m'=L_4(\mu')$. Then $|L_i(d)|\le N$ for $1\le i\le3$, and $|m|,|m'|\le4N$. There exist $p_1,p_2,p_3\in\mathcal G_M$ and $p\in\mathcal P_m,\ p'\in\mathcal P_{m'}$ satisfying
$$
 |\mathcal A_{f_i}(L_i(d),p_i)|\ge N/Q_0\quad(1\le i\le3),
 \qquad |\mathcal A_w(m,p)|,\ |\mathcal A_w(m',p')|\ge N/Q_0.
$$
Putting $\xi_i=\theta_{p_i}$ for $i\le3$ and $\xi_4=\theta_{p'}-\theta_p$, these same witnesses satisfy
$$
 \begin{split}
 \|k(\xi_1+\xi_3)+j(\xi_4-\xi_2)\|_{\mathbb T}&\le Q_0K/N,\\
 \|j(\xi_1-\xi_3)+k(\xi_2+\xi_4)\|_{\mathbb T}&\le Q_0K/N.
 \end{split}                                                            \tag{9}
$$
All the shifts in these five ambiguity transforms are ordinary integers. The tuple count, both signed fourth shifts and the membership of the two fourth frequencies in their respective lists will be needed at the next stage.

### A uniform family of translates

Use the signed representative $\sigma(i)=i$ for $0\le i<50N$ and $\sigma(i)=i-M$ for $50N\le i<M$. For $r\in B_{2N}$ we have
$$
 w([r+i])=w(r+\sigma(i)).
$$
Indeed $|r+\sigma(i)|\le52N$, so if either argument lies in $B_{2N}$ then the two arguments agree, since their difference is divisible by $100N$. Otherwise both values vanish. Thus for any unit $p$,
$$
 \overline{c_w(i,p)}=M^{-1}\mathcal A_w(\sigma(i),p).
$$
An active list forces $|\sigma(i)|\le4N$ and every member has ambiguity magnitude at least $Mt\ge N/Q_0$.

Put $L=\lfloor H/K\rfloor$ and use the same finite set of draws at every slope,
$$
 \mathcal B=\{0,\ldots,M-1\}\times\{0,\ldots,L-1\},\qquad B=|\mathcal B|.
$$
We have $L\ge1$, $LP\le N$, $H^2\le2NL$, and $B\ge H^2$. Fix $z=(k,j)$ and choose integers $A_0,B_0$ with $kA_0+jB_0=1$. Given $e_0=(i,h_0)\in\mathcal B$, first set $\lambda_0=\sigma(i)(B_0,A_0)$, then set
$$
 \mu(e_0)=\lambda_0+
    \left(h_0-\left\lfloor L_3(\lambda_0)/E\right\rfloor\right)(k,-j).
$$
Now $L_4(\mu(e_0))=\sigma(i)$ and
$L_3(\mu(e_0))=(L_3(\lambda_0)\bmod E)+Eh_0$. The former determines $i$, and the latter then determines $h_0$. Hence this map is injective. The absolute values of the third and fourth coordinates are at most $4N$ and $50N$, respectively. The norm identity gives $\mu(e_0)\in B_{60H}^2$.

Write $F_z(\lambda)=f_1(x)f_2(y)f_3(u)$, $A_{z,e_0}(\lambda)=F_z(\lambda)T_i(v)$, and $\mathcal Z=B_{100H}^2$. For a nonzero term of $F_z$, $x,y\in I$ imply $\lambda\in\mathcal L$. The translated vector $\lambda+\mu(e_0)$ then lies in $\mathcal Z$. Define
$$
 G_z(\nu)=\sum_{e_0\in\mathcal B} A_{z,e_0}(\nu-\mu(e_0)),\qquad
 V=|\Gamma|\,|\mathcal L|\,B.
$$
Repeating each $i$ exactly $L$ times and translating the lift gives the exact identity
$$
 V\Lambda(f_1,f_2,f_3,\mathcal D)
 =\sum_{z\in\Gamma}\sum_{\nu\in\mathcal Z}
      w([L_4(\nu)])\operatorname{Re}G_z(\nu).
$$
Only the common fourth factor is evaluated at a cyclic representative. The support condition on $F_z$ justifies replacing the translated disks by the common box. Let $\mathcal T=\sum_{z,\nu}|G_z(\nu)|^2$ and $\mathcal N=|\Gamma|B^2$. Cauchy–Schwarz yields
$$
 (V/U)^2\le|\Gamma|\,|\mathcal Z|\,\mathcal T,\qquad
 \mathcal T\ge\mathcal N H^2/U^3,                                       \tag{Q4.1}
$$
since $|\mathcal L|\ge H^2$, $|\mathcal Z|\le50000 H^2$ and $U\ge50000$.

### The paired expression

At fixed slope take ordered draws $e_0=(i,h_0)$ and $e'_0=(i',h'_0)$, with translates $\mu,\mu'$ and difference $d=\mu-\mu'$. The cross term from $|G_z|^2$ is
$$
 C(z,e_0,e'_0)=\sum_{\nu\in\mathcal Z}
 \overline{A_{z,e_0}(\nu-\mu)} A_{z,e'_0}(\nu-\mu').
$$
For a real signal let $\Delta_s f(r)=f(r+s)f(r)$, and put $g_i=\Delta_{L_i(d)} f_i$ for $1\le i\le3$. For any three functions $g_1,g_2,g_3$ supported in $B_{2N}$ and any unit $\omega$, set
$$
 \mathcal M_z(g_1,g_2,g_3;\omega)=
 \sum_{\lambda\in B_{10H}^2}g_1(x)g_2(y)g_3(u)\omega^v.
$$
The first two supports force $\lambda\in B_{3H}^2$ by the norm identity. In the cross term, translating back by $\mu$ and using the support of the original three factors gives
$$
 C(z,e_0,e'_0)=
 \sum_{p\in\mathcal P_i}\sum_{p'\in\mathcal P_{i'}}
   \overline{a_i(p)}a_{i'}(p')\, (p')^{L_4(d)}
   \mathcal M_z(g_1,g_2,g_3;e(\theta_{p'}-\theta_p)).                 \tag{Q4.2}
$$
This fixes the sign of the fourth frequency in (9). In particular, if $|C|>H^2/U^{10}$, some retained pair has $|\mathcal M_z|>H^2/U^{10}$ because the absolute coefficient sums are at most one. Such a term requires $|L_i(d)|\le N$ for each $i\le3$.

For later upper bounds, consider any of $L_1,L_2,L_3$. Its coefficients are primitive and at least one has magnitude at least $K/2$. The counting observation in Q3 bounds the size of each fiber in $B_{200H}^2$ by $2(800H/K)+1\le2000H/K$. Since $|g_2|,|g_3|\le1$ and $\sum_r|g_1(r)|\le N$ by Cauchy–Schwarz, we get uniformly
$$
 |\mathcal M_z(g_1,g_2,g_3;\omega)|\le2000H^2,\qquad |C|\le2000H^2.       \tag{Q4.3}
$$
The second bound follows from (Q4.2). No pointwise bound on $f_1$ is needed.

### A smooth Fourier truncation

For a function $g$ supported in $I$, define
$$
 b_g(p)=M^{-1}\sum_{x\in B_{2N}}g(x)p^{-x},\qquad
 \mathcal K_g=\{p\in\mathcal G_M: |b_g(p)|\ge\tau\}.
$$
Use the cutoff
$$
 \chi(x)=N^{-1}\#\{0\le r<N:0\le x+r<2N\}.
$$
It takes values in $[0,1]$, is one on $I$, vanishes outside $B_{2N}$, and satisfies $|\chi(x)-\chi(y)|\le|x-y|/N$. The last statement follows by counting the interval overlap, whose length is
$\max(0,\min(N,2N-x)-\max(0,-x))$.

For $S\subseteq\mathcal G_M$ put $P_S(x)=\sum_{p\in S} b_g(p)p^x$. Define the approximant and residual by
$$
 g^+(x)=\chi(x)P_{\mathcal K_g}(x),\qquad
 g^-(x)=\chi(x)P_{\mathcal G_M\setminus\mathcal K_g}(x).
$$
Grid inversion on $B_{2N}$ gives $g=g^++g^-$. Both sums of squared magnitudes are at most $\sum|g|^2$. Indeed Parseval gives $M\sum_p |b_g(p)|^2=\sum|g|^2$. Furthermore,
$$
 \sum_{x\in B_{2N}}|P_S(x)|^2
 =\sum_{p\in S}\overline{b_g(p)}
        \sum_{x\in B_{2N}}P_S(x)p^{-x}.
$$
Cauchy–Schwarz with Parseval for the inner transform gives the asserted bound on the unmasked sum, and multiplication by $\chi$ can only reduce it.

Write $W(\theta)=\sum_x\chi(x)\theta^x$. For unit $\theta$ the formula for the overlap gives
$$
 W(\theta)=N^{-1}\Big(\sum_{0\le r<N}\theta^{-r}\Big)
                         \Big(\sum_{0\le s<2N}\theta^s\Big).
$$
Cauchy–Schwarz and grid orthogonality on each interval yield
$\sum_{p\in\mathcal G_M}|W(\theta p)|\le\sqrt2 M\le2M$.
Consequently the normalized polynomial of the residual satisfies
$$
 |S_{g^-}(\theta)|\le N^{-1}\sum_{p\notin\mathcal K_g}|b_g(p)|\,|W(\theta p)|
      \le 200\tau\le (U^{30})^{-10^6}.                                   \tag{Q4.4}
$$
Here and below the omitted frequencies are taken from $\mathcal G_M$. If $\sum|g|^2\le NU^{40}$ then
$$
 \sum_{p\in\mathcal K_g}|b_g(p)|\le\tau^{-1}\sum_p|b_g(p)|^2
                  \le U^{100000100}.                                    \tag{Q4.5}
$$

### A contraction on the integer lift lattice

We next give the replacement estimate, including nonprimitive determinant triples. Put $(a,b_1,c)=(R,-D,-E)$, and call the slope regular for this estimate if $|R|,|D|\ge P/U^{30}$. These and $E$ are then all at least $P/U^{30}$. Each two of their absolute values have gcd at most two. To check this, both $E$ and $R$ are individually coprime to $k$ and to $j$ by primitivity. Hence $\gcd(E,|D|)$ and $\gcd(|R|,|D|)$ divide two. A common divisor of $R,E$ divides $2j^2$, so it too divides two. In particular each determinant has gcd at most four with the product of the other two, by the prime factorization inequality $\gcd(a,bc)\le\gcd(a,b)\gcd(a,c)$.

Let $m=100N|ab_1c|$. For any unit complex $X,Y,Z$, form
$$
 T=\sum_{\zeta\in\mathcal G_m}
 S_{g_1}(X\zeta^a) S_{g_2}(Y\zeta^{b_1}) S_{g_3}(Z\zeta^c).
$$
In the present estimate the $g_i$ may be any complex functions supported in $B_{2N}$. Suppose the last two have $\sum |g_i|^2\le NU^{40}$ and the first satisfies
$$
 \mathcal E_{|b_1c|}(g_1,\theta)\le U^{-1000}
       \quad\text{for every unit }\theta.                                \tag{Q4.6}
$$
We claim $|T|\le m/(PNU^{100})$. Write $A,B,C$ for the magnitudes of the three factors as functions of $\zeta$. Set $l=\operatorname{lcm}(|b_1|,|c|)$. The second and third functions are invariant under the corresponding root subgroups. For a fixed $\zeta\in\mathcal G_m$ use the orbit $\zeta\mathcal G_l$. On this orbit,
$$
 \sum_{u\in\mathcal G_l} A(\zeta u)^2\le4U^{-1000}.
$$
Indeed one may enlarge the sum to $\mathcal G_{|b_1c|}$ first. The map $u\mapsto u^a$ has every fiber of cardinality at most $\gcd(|a|,|b_1c|)\le4$, by dividing two elements of the same fiber. This proves the bound from (Q4.6). On the same orbit (Q3.2) applied to $B^2,C^2$ gives
$$
 \left(\sum_{u\in\mathcal G_l} A B C(\zeta u)\right)^2
 \le \frac{4U^{-1000}}{l}
      \left(\sum_{u\in\mathcal G_l} B(\zeta u)^2\right)
      \left(\sum_{u\in\mathcal G_l} C(\zeta u)^2\right),
$$
where $A B C(\zeta u)$ denotes the pointwise product. Sum the square-root inequalities and use Cauchy–Schwarz over the orbits. Each orbit may equally be counted once per element and the common multiplicity $l$ canceled. The same bound holds for the full-grid sums. Orthogonality gives
$$
 \sum_{\zeta\in\mathcal G_m} B(\zeta)^2
 =\frac{m}{N^2}\sum |g_2|^2\le \frac{mU^{40}}{N}
$$
and likewise for $C$, since $4N|b_1|,4N|c|<m$. As $P^2\le lU^{61}$, this proves
$$
 |T|^2\le\frac{4U^{-1000}}{l}\left(\frac{mU^{40}}N\right)^2
       \le\left(\frac{m}{PNU^{100}}\right)^2.
$$
The argument permits any permutation of the three positions with the associated determinants.

To identify the lattice exactly, $x,y,u$ must satisfy
$$
 ax+b_1y+cu=0,\qquad E\mid kx-jy,\qquad E\mid jx+ky.                   \tag{Q4.7}
$$
Conversely, set $h=(kx-jy)/E$ and $b_0=(jx+ky)/E$. These solve the two original equations for $x,y$, and the equation in (Q4.7) then forces $u=L_3(h,b_0)$. The solution is unique. In addition $Dx+Ry=Ev$. For $x,y\in B_{2N}$ the norm identity gives $\lambda\in B_{3H}^2$, so the box in $\mathcal M_z$ includes every such solution.

For a unit $\omega$ choose $W$ with $W^E=\omega$. The two divisibility conditions in (Q4.7) have exact indicator
$$
 E^{-2}\sum_{\rho,\eta\in\mathcal G_E}\rho^{kx-jy}\eta^{jx+ky}.
$$
Take $X=W^D\rho^k\eta^j$, $Y=W^R\rho^{-j}\eta^k$ and $Z=1$ in $T$. Expanding, the sum over $\zeta$ enforces the equation in (Q4.7) exactly, since on the support $|ax+b_1y+cu|\le2N(|a|+|b_1|+|c|)<m$. After averaging in $\rho,\eta$, the remaining twist is $W^{Dx+Ry}=\omega^v$. Thus $\mathcal M_z$ is $N^3/m$ times the mean of these $T$. Under the hypotheses of the contraction,
$$
 |\mathcal M_z(g_1,g_2,g_3;\omega)|\le
      \frac{N^2}{PU^{100}}=\frac{H^2}{U^{100}}.                          \tag{Q4.8}
$$
The two congruence filters retain exactly the lift lattice even when both slope coordinates are odd. The proof uses no assumption that the unscaled determinant orders are pairwise coprime.

### Exceptional sets before selecting the frequencies

For the three positions let
$$
 M_1(z)=|D|E,\qquad M_2(z)=|R|E,\qquad M_3(z)=|RD|.
$$
A derivative $g$ is admissible at $z$ for position $i$ if
$$
 \sum |g|^2\le NU^{40},\qquad
 \mathcal E_{M_i(z)}(g^-,\theta)\le U^{-1000}\quad (|\theta|=1).
$$
The same $\tau$ is used in every position. At a regular slope with all three derivatives admissible, linearity and (Q4.8) give
$$
 |\mathcal M_z(g_1,g_2,g_3;\omega)|
 \le |\mathcal M_z(g_1^+,g_2^+,g_3^+;\omega)|+3H^2/U^{100}.             \tag{Q4.9}
$$
Indeed the three remaining terms contain $g_1^-,g_2^-,g_3^-$ respectively, with earlier inputs replaced by their approximants and later inputs left unchanged. Each other factor meets the required squared norm bound.

For precision we spell out how often these hypotheses can fail. The determinant count **Packet.small_count**, applied separately to $|R|$ and $|D|$ with cutoff $P/U^{30}$, bounds the number of irregular slopes by
$80U^3|\Gamma|/U^{30}\le|\Gamma|/U^{20}$.
For any fixed $g$ meeting the norm condition, its residual depends only on $g$ and $\tau$. It meets the Q2 norm bound in the unit $U^{30}$ and the supremum condition by (Q4.4). For each $M_i$ the one-slope version **Packet.recovery_packet** thus gives
$$
 \sum_{z\in\Gamma}\mathcal E_{M_i(z)}(g^-,\theta_z)
        \le |\Gamma|/U^{3000}
$$
for all choices of the unit translates. Select a violating translate wherever one exists. The number of failures is at most $|\Gamma|/U^{2000}$ and in particular at most $|\Gamma|/U^{30}$. Without assuming the norm bound, the number $A_i(g)$ of failing slopes obeys
$$
 A_i(g)\,U^{30}N\le|\Gamma|\left(N+\sum |g|^2\right).
$$
In the case of excessive norm this follows from $A_i(g)\le|\Gamma|$.

For each $f_i$, translation on the integers gives
$$
 \sum_{s\in B_N}\sum_x|\Delta_s f_i(x)|^2
 \le\left(\sum_x|f_i(x)|^2\right)^2\le N^2.
$$
Even the weaker bound $25N^2$ used in the formal estimates suffices. Summing the preceding failure bound over the $2N+1$ shifts and using $U^{10}\ge28$ bounds the number of bad pairs $(z,s)$ in the full product $\Gamma\times B_N$ by $N|\Gamma|/U^{20}$ for each position.

Return to the ordered draws. Fix the second draw, the slope and a prescribed value of $L_i(d)$. The first draw maps injectively to the difference $d$, all of whose coordinates lie in $B_{200H}$. The line bound above gives at most $2000H/K\le2000B/N$ first draws. Consequently the number of ordered samples falling in one of the three sets of bad pairs or on an irregular slope is at most
$$
 \left(1+3\cdot2000\right)\mathcal N/U^{20}=6001\mathcal N/U^{20}.       \tag{Q4.10}
$$
This deduction uses the fixed-shift packet estimate over the full slope space before pulling back by the difference maps. An output shift outside $B_N$ has no nonzero term in (Q4.2) and needs no exceptional charge.

### Extracting the frequencies

Take a nonexceptional sample with $|C|>H^2/U^{10}$. Choose the pair $p,p'$ in (Q4.2) with $|\mathcal M_z|>H^2/U^{10}$ and put $s=\theta_{p'}-\theta_p$. Expand the three approximants in (Q4.9). For each choice $p_i\in\mathcal K_{g_i}$ write
$$
 \alpha=k(\theta_{p_1}+\theta_{p_3})+j(s-\theta_{p_2}),\qquad
 \beta=j(\theta_{p_1}-\theta_{p_3})+k(\theta_{p_2}+s).
$$
The pure sum is
$$
 \Sigma(\alpha,\beta)=
 \sum_{\lambda=(h,b_0)\in B_{10H}^2}
       W_z(\lambda)e(h\alpha+b_0\beta),\qquad
 W_z(\lambda)=\chi(x)\chi(y)\chi(u).
$$
Its phase is exactly the product of the four phases in the approximated expression. We claim that some choice satisfies $6000H^2\le Q_0|\Sigma(\alpha,\beta)|$. Otherwise, by (Q4.5), the approximated expression has magnitude at most
$$
 (U^{100000100})^3\,6000H^2/Q_0\le H^2/U^{100}.
$$
Here $6000(U^{100000100})^3U^{100}\le U^{10^{10}}$ for sufficiently large $U$. Including the three errors would give $\lvert\mathcal M_z\rvert\le4H^2/U^{100}<H^2/U^{10}$, a contradiction. This also excludes empty retained lists.

For a coordinate unit vector $t_0$ the difference $|W_z(\lambda)-W_z(\lambda+t_0)|$ is at most $12K/N$. Indeed each linear form changes by at most $4K$ and $\chi$ is $1/N$-Lipschitz. The support of $W_z$ lies in $B_{3H}^2$, so it and its translate are contained in $B_{10H}^2$. Subtracting the translated sum gives, for either $\gamma=\alpha$ or $\gamma=\beta$,
$$
 |e(\gamma)-1|\,|\Sigma(\alpha,\beta)|
     \le |B_{10H}^2|\,12K/N\le6000H^2K/N.
$$
Using $4\|\gamma\|_{\mathbb T}\le|e(\gamma)-1|$ proves (9). Each $|b_{g_i}(p_i)|\ge\tau$ implies
$|\mathcal A_{f_i}(L_i(d),p_i)|\ge M\tau\ge N/Q_0$. The two fourth witnesses were already obtained with their required signed shifts.

### Cardinality and applicability

Let $W$ denote the number of ordered samples whose tuple $(z,\mu',d)$ meets the required conditions, and let $A$ be the number excluded in (Q4.10). Triangle inequality after expanding the square defining $\mathcal T$, (Q4.3), and the preceding extraction give
$$
 \frac{\mathcal N H^2}{U^3}
 \le\mathcal T\le \frac{\mathcal N H^2}{U^{10}}+(W+A)2000H^2.
$$
Since $A\le6001\mathcal N/U^{20}$, this implies $W\ge\mathcal N/U^4$ for sufficiently large $U$. To check the constants, a smaller $W$ would give an upper bound of $13000000\mathcal N H^2/U^4$, whereas we may take $U\ge10^{100}$. The ordered draws are recovered from the tuple by injectivity of the translate construction, first for $\mu'$ and then for $\mu'+d$. Thus the count is also a count of distinct tuples. The slope lower bound $P\le4U|\Gamma|$, the bound $B\ge H^2$ and $4U^5\le Q_0$ imply
$$
                       W\ge PH^4/Q_0.
$$

All size conditions above are eventual for the fixed positive $b$, independently of the input functions. In particular $K\ge8$, the divisor-count bounds and the order-size inequalities for the packet theorems hold eventually in both units $U$ and $U^{30}$. This proves the claimed simultaneous extraction with its dependence on the shifts intact.

## Q5. Coherent frequency choices

Now use $n=N$, $r=n/K$ and the notation in (9). A peak at $(s,\xi)$ means a lower bound on the magnitude of the unnormalized integer ambiguity transform at shift $s$ and unit complex number $e(\xi)$. In this section $Y=Q_0$ at the first pairing and is reset to $W$ at the second pairing. All lists are on the $100n$ grid.

**Four simultaneous differences.** Use ordinary integer shifts. On the padded interval $[-6n,6n]$ the vector $f(x+s)z^{-x}$ tested against $f(x)$ gives the ambiguity transform of $f$, for each of the four slots. Here $|s|\le4n$, the individual signals are supported on $[-2n,2n]$, their squared norms are at most $5n$ and $z$ runs over the $100n$th roots of unity. A change of variables shows that the modulus of the inner product of two such vectors is the modulus at the differenced shift and frequency. For four families indexed by a common set $I$ with responses at least $n/Y$, tensor the four families and align the phases against the common tensor test. The square of the sum of response moduli is bounded by the mass of that test times the sum of all mutual correlation moduli. Each of the latter is at most $(5n)^4$. If its modulus reaches $n^4/Y^{10}$ all four individual correlations reach $n/Y^{12}$. At least $|I|^2/Y^{10}$ ordered pairs meet this threshold. This also applies to a pair of slots by repetition.

**Horizontal pairs.** Write $r=n/K$ and $Y=n^{10^{20}b}$. A stem consists of a slope, the reference point and the vertical increment. The horizontal increment is free. Of the at least $K^2r^4/Y$ labelled successes at least $K^2r^3/Y^2$ stems have $r/Y^2$ increments each. The list at the fixed fourth shift has cardinality at most $Y$, by the original peak bound. Fix one frequency in this list on at least $r/Y^3$ increments before taking horizontal pairs. This gives at least $r^2/Y^{16}$ ordered pairs per stem. The reference term cancels exactly. Writing $t$ for the difference of horizontal increments gives the four shifts $kt,-jt,kt,jt$ and a minus sign for the last differenced frequency in the two congruences. Their errors are at most $2YK/n$. In detail, if $X,Z'$ are the first and third frequency differences and $Y',U'$ the second and fourth, put
$$
 A_k=X+Z',\quad B_k=X-Z',\quad C_j=-U'-Y',\quad D_j=Y'-U'.
$$
These are initially labels of a triple. Subtracting (9) gives
$$
 \|k A_k+j C_j\|_{\mathbb T},\quad
 \|j B_k+k D_j\|_{\mathbb T}\le 2YK/n.                                  \tag{11}
$$
Subtracting the fourth terms is legitimate because the same reference frequency was fixed before pairing. Every triple has at most $Yr^4$ preimages from the two reference coordinates, the vertical increment and one horizontal increment. Thus there are at least $K^2r/Y^{20}$ distinct triples, including their full alignment and peak data.

**Pruning and selection.** For both graph arguments work in the whole signed box $|t|\le800r$, $|k|,|j|\le4K$. The first application already has $|k|,|j|\le2K$, and the bound on $t$ follows from the first two differenced supports and $k^2+j^2\ge K^2$. For each signal the sum of squared derivative norms over all shifts is at most $(5n)^2$. Parseval on a grid of size $20000n$ containing all the allowed frequencies therefore bounds the total list size at threshold $n/Y^{12}$ by $500000nY^{24}$. At most $500000n/Y^{36}$ shifts have lists longer than $Y^{60}$. Each nonzero shift has at most $2Y$ signed representations as the indicated product. Allow the unused coordinate its whole range. Dropping these exceptions in each slot, together with zero steps and either coordinate below $K/Y^{30}$, leaves at least $K^2r/Y^{21}$ triples. This estimate is made before restricting to a step. Deterministically number each list and fix one four-tuple of ranks on a subset of size at least $K^2r/Y^{261}$. This fixes the same choices at each vertex. For the counts here, the number of stems is $O(K^2r^3)$ with $O(r)$ possible increments each. Restricting to stems of degree at least $r/Y^2$ loses $O(K^2r^4/Y^2)$ successes. The bounds for pruning are $O(K^2)$ triples at step zero, $O(r K^2/Y^{30})$ at short coordinates and $O(n K/Y^{35})$ at long lists. All are $o(rK^2/Y^{20})$. After fixing ranks discard steps with fewer than $K^2/Y^{262}$ edges, losing $O(rK^2/Y^{262})$ triples, then use the $O(K^2)$ bound per remaining step. This gives $2r/Y^{263}$ steps with at least $K^2/Y^{262}$ edges each.

**First graph.** Use [Graph.difference](Unconditional773/Graph.lean#L254) with unit $L=Y^{1000}$. The needed arithmetic is proved in Q6. With $W=L^{1000}$, on at least $2r/W$ steps there is a set of at least $K/W$ indices such that the sum $A_k$ and difference $B_k$ of the actual first and third frequencies satisfy
$$
 \|k A_k-T\|\le WK/n,\qquad\|m B_k-k\theta\|\le W/n,
 \qquad 1\le m\le W.
$$
Both input peaks survive at threshold $n/W$.

**Second graph.** Repeat the pairing with those two slots in unit $W$ to produce at least $K^2/W^{12}$ pairs at each such step. Relabel $(k+d,k)$ by $(d,k)$ and apply the full-box pruning and selection just proved with $Y$ replaced by $W$. Only two ranks are needed. The sum of the resulting two frequencies is $U_d$ at a fixed step, and equals $A_{k+d}-A_k$ modulo one. The total before pruning is at least $2rK^2/W^{13}$, so the same bounds apply. The step selection gives at least $2r/W^{263}$ steps with $K^2/W^{262}$ edges at each step. The rows with fewer than $K/W^{300}$ entries and any set of fewer than $K/W^{300}$ other rows together have $O(K^2/W^{300})$ entries. Hence a second row selection yields at least $K/W^{300}$ choices of $d$ with at least $K/W^{300}$ choices of $k$ for each. [Graph.graph_sum](Unconditional773/Graph.lean#L798) gives the progression witnesses specified in Q7 with $V=W^{100000}$, so $u=10^{31}b$. The argument keeps each actual first-slot peak through the last step.

## Q6. Congruences on the two graphs

### Setting and uniform losses

Put $K=n^{1/1000}$. For either argument let $L=n^c$ with fixed $0<c\le10^{-29}$. The estimates use
$$
 L\ge10^8,\qquad L^{200000}\le K,\qquad K^4\le n,\qquad
 \max_{1\le m\le2n}\tau(m)\le L .
$$
Here $\tau$ counts positive divisors. These conditions hold eventually by the exponent bound and ordinary divisor growth. Here $R=Y^{1000}$ in the notation of the first pairing. The first argument uses $L=R$ with the stronger hypothesis $c\le10^{-33}$. The second argument uses $L=W=R^{1000}$. All thresholds are uniform in the graph, the phases and the chosen witnesses. Write $\|x\|$ for distance to the nearest integer.

We use a counting estimate in both arguments. In a bipartite graph with both sides of size at most $40K$ and at least $K^2/Y$ edges, at least $K/(100Y)$ rows have degree at least $K/(100Y)$. Otherwise the low-degree rows and the high-degree rows contribute at most $40K^2/(100Y)$ each. In particular when $Y=L^{600}$ this gives at least $K/L^{601}$ rows of degree at least $K/L^{601}$. The estimate also applies after transposition.

### Difference estimate

At a fixed step let the graph have vertex sets contained in $[-2K,2K]\cap\mathbb Z$ and at least $K^2/R$ edges. Suppose the labels satisfy
$$
 \|k A_k+j C_j\|,\ \|j B_k+k D_j\|\le RK/n
$$
on every edge. The first-coordinate vertices used in the application also obey $|k|\ge K/R$. We seek one positive integer $m\le W$ and two reals $\theta,T$ valid on a set $I$ of size at least $K/W$, with
$$
 \|m B_k-k\theta\|\le W/n,\qquad
 \|k A_k-T\|\le WK/n .
$$

In [graph_difference](Unconditional773/Graph.lean#L254), first keep vertices $k$ of degree at least $K/(100R)$. There are at least $K/(100R)$ such vertices. Now use the incidence lemma [recover_finite](Unconditional773/Lattice.lean#L1699) with step $k$, spatial index $j$, phase $B_k$, witness $-D_j$, and constant atom weight $1/(5K)$. This uses precisely the second relation of (11). The incidence parameters are $H=N=\lfloor2K\rfloor$, $Z=R^4$, $G=Z^4$, $D=\lceil Z^{12}\rceil$ with three further coordinates and coefficient length $H$. The first anchor and the common divisor are chosen by weighted counting as in the Q8 proof. The incidence error $RK/n$ is small enough even at this length. The intermediate loss is at most $R^{200}$.

For clarity, in the finite incidence lemma of Q8 the supported sets are the neighbours of the right vertices restricted to the high-degree first vertices. The law has total mass at most one since $2H+1\le5K$, and the marginal $1/(5K)$ is at most $Z/H$. The available step count is at least $K/(100R)\ge H/Z$, and the mass per step is at least $1/(500R)\ge1/Z$. The coefficient length in that lemma is $H$, independent of the graph loss $R$. Its scale tests with $d=3$ follow from
$$
 Z\cdot128 Z^3(2Z)^3 =1024 Z^7\le Z^{12},\qquad
 4(12 Z^2)^3\le Z^{10},\qquad
 16D\le Z^{14}\le H .
$$
Also $G\le H$ gives $4Z^3(2H/G+1)\le12H/Z\le H$. Using $D\le Z^{13}$,
$$
  10^8D^2G^3R\le R^{154}\le R^{200},\qquad
  R^{200}K^2\le K^3\le n .
$$
As $H\le2K$, the error condition $8192D^2\cdot6(3+1)G^2H(RK/n)\le1$ follows. Since $H\ge K$, the output has at least $K/R^{200}$ vertices with $m\le R^{200}$ and error at most $R^{200}/n$.

The retained vertices still have high degree in the original graph. At most $40K$ choices of the neighbour are available. Averaging once more selects a single common neighbour $j_0$ for at least $K/(4000R^{201})\ge K/R^{1000}$ of them. The first relation of (11) supplies a common intercept $T=-j_0 C_{j_0}$. The lower bound on the sizes of the first coordinates is allowed by the endpoint statement, although this argument can also discard the short potential anchors itself.

### Linear tests for the sum estimate

Use the simultaneous linear test in Q8. In the present units let $L=W$ and $1\le P\le W^{30000}$. Suppose at least $K/P$ distinct integers $r$ of absolute value at most $16K$ satisfy $\|rx\|\le XK$, where $0\le X\le W^{30000}K/n$. There exists an integer $1\le q\le WP$ with
$$
 \|qx\|\le WP^2X.
$$
Indeed use spatial radius $N=\lceil16K\rceil\le32K$ and density factor $D=\lceil32P\rceil\le64P$. Then $N\le D(K/P)$ and $16D\le N$. The error test is satisfied since
$$
 1024D^2 XK\le W^{90001}K^2/n\le1.
$$
The simultaneous estimate gives $q\le8D\le WP$ and error at most $256 D^2 XK/N\le WP^2X$.

The [multiplier version](Unconditional773/Graph.lean#L413) permits a different integer $1\le q_r\le M$ on each input, with $\|r q_rx\|\le XK$. Assume $PM\le W^{30000}$. Pigeonhole over $\lfloor M\rfloor$ to obtain at least $K/(PM)$ indices with a common multiplier. Applying the preceding test to the multiplied phase gives a positive integer at most $W(PM)M$ and error at most $W(PM)^2X$ on the original phase.

### Sum estimate

Let $I$ be a set of vertices with the two conclusions of the difference estimate. Assume $2X_k=A_k+B_k$ for $k\in I$. For at least $K/W^{300}$ distinct differences $d$, assume that a single $U_d$ satisfies $A_{k+d}-A_k=U_d\bmod1$ for at least $K/W^{300}$ vertices $k$ with $k,k+d\in I$. These are the output hypotheses of the paired derivative and list argument, before any arithmetic extraction. Fix one such $d$. The two identities in [sum_identities](Unconditional773/Graph.lean#L712) give
$$
 \|d A_k+(k+d)U_d\|\le 2WK/n,\qquad
 \|k(k+d)U_d+dT\|\le W^2K^2/n.
$$
For the first bound subtract $kA_k-T$ from $(k+d)A_{k+d}-T$ and substitute the exact congruence. Multiplication by $k$ and subtraction of $d(kA_k-T)$ give the second bound, using $|k|\le2K$, $|d|\le4K$ and $8W\le W^2$.

To test the quadratic, take popular differences $h$ of this set. The ordered pairs give at least $K^2/W^{600}$ incidences $(k,h)$ and $|h|\le4K$. There are at least $K/W^{601}$ such differences, each with as many choices of $k,k+h$. Subtraction tests $hU_d$ on the distinct integers $2k+d+h=(k+d)+(k+h)$ of absolute value at most $4K$. Its error is at most $2W^2K^2/n\le W^3K^2/n$. The linear estimate with $P=W^{601}$, $X=W^3K/n$ gives a multiplier at most $W^{602}$ and error $W^{1206}K/n$. Use the multiplier version over $h$ with $P=W^{601}$, $M=W^{602}$ and $X=W^{1206}/n$. This proves [quadratic_test](Unconditional773/Graph.lean#L624), giving a multiplier at most $W^{1806}$ and error $W^{3613}/n$.

If $l_d$ is this multiplier, the other identity gives
$$
 \|d l_d A_k\|\le (2W^{1807}+2W^{3613})K/n\le W^{3614}K/n.
$$
Indeed the $U_d$ error is multiplied by $|k+d|\le2K$. Transpose the incidence graph of $(d,k)$. For each of at least $K/W^{601}$ vertices there are at least $K/W^{601}$ choices of $d$. This uses both original incidence lower bounds and the full ranges $|d|\le4K$, $|k|\le2K$. For each such vertex apply the multiplier version with $P=W^{601}$, $M=W^{1806}$ and $X=W^{3614}/n$ to obtain $q\le W^{4214}$ with $\|q A_k\|\le W^{8429}/n$. Combining with $m B_k=k\theta\bmod1$ up to $W/n$ and $2X_k=A_k+B_k$ gives the common slope $\theta/(2m)$ with a denominator $2mq$ that may depend on $k$. Precisely,
$$
 2mq\left(X_k-k\theta/(2m)\right)=m(qA_k)+q(mB_k-k\theta).
$$
Thus $2mq\le W^{4216}$, and the right side is within $(W^{8430}+W^{4215})/n$ of an integer. Taking $V=W^{100000}$, the theorem [graph_sum](Unconditional773/Graph.lean#L798) provides a set $I'\subseteq I$ of size at least $K/V$ and a common real $\alpha$ such that for each $k\in I'$ some positive integer $d_k\le V$ satisfies $\|d_k(X_k-k\alpha)\|\le V/n$. The subsequent finite covering of frequency errors uses this variable-denominator form.

## Q7. A single measure for all progressions

Write $V=n^u$, $Z=V^{100}$, $Y=Z^{20000}$, $H=2n/K$. For at least $H/V$ distinct steps $|t|\le400H$ and a fixed slope $\theta_t$ at each step, Q5 and Q6 give at least $K/V$ multipliers $|k|\le2K$ with $0<|kt|\le2n$ and an ambiguity peak at $\xi$ of size at least $n/V$ in the unnormalized transform. The offset $\xi-k\theta_t$ need only have a positive multiplier $d\le V$ with distance to integers after multiplication at most $V/n$. This permits the denominator to vary with $k$.

For $f$ supported in $[-n,n]$ put
$$
 A_f(s,z)=\sum_{x=-n}^{n}f(x+s)\overline{f(x)}z^{-x}.
$$
Use all pairs $(r,z)$ with $|r|\le2n$ and $z^{10000n}=1$ as atoms, with weight $|A_f(r,z)|^2/(10000n^3)$. Write $z=e(\phi)$. Orthogonality is exact for every $|s|\le2000n$ because the only multiple of $10000n$ that can occur as $s+x-y$ is zero. It gives
$$
 |A_f(s,e(\xi))|^2=n^2\sum_{r,z}\mu(r,z)e(s\phi-r\xi).
$$
If $\sum|f|^2\le n$ the total mass is at most one, and if $|f|\le L$ the first marginal is at most $L^2/n$. For the identity expand the squared modulus inside $\mu$ and take the two input indices to be $x+s$ and $x$ after orthogonality. Summing in $r$ then gives the square of the original ambiguity transform. The marginal is $n^{-2}\sum_x|f(x+r)f(x)|^2$, proving both bounds. The largest shift used in summing over the whole multiplier interval is $1600n$.

**Truncation and the common measure.** For the measure use $f$ equal to the given signal $a$ cut at $V^{10}$. Put $l_s=\sum_x|\Delta_s a(x)-\Delta_s f(x)|$. The sum over $|s|\le2n$ is at most $2n^2/V^{10}$ by the elementary $\ell^1$ tail bound. Each nonzero product $kt$ has at most $2V$ representations eventually. The same truncation is used for every step.

**Covering the offsets.** For real $D,E,V\ge1$, integer $1\le d\le D$ and $\|dx\|\le E/n$, one of at most $20D^2 E V^2$ centers $\rho$ satisfies $\|x-\rho\|\le1/(nV^2)$. The centers sum a rational residue and a multiple of $1/(nV^2)$ obtained by rounding. The shifted transform changes in norm by at most $8n/V^2$. For any witness at $\xi$ with $x=\xi-k\theta_t$ and $D=E=V$, this gives
$$
 n^2\le4V^2\sum_\rho |A_f(kt,e(k\theta_t+\rho))|^2+4Vn l_{kt}.
$$
Sum over the entire cover. If the mass of $\|t\phi-r\theta_t\|\le Z/K$ is less than $1/Z$, geometric cancellation in the signed interval of $k$ gives an upper bound $6n^2K/Z$ on each center's sum of squares. Thus such a step must have $nK\le8V^2\sum_k l_{kt}$ on the nonzero products in range. Indeed the full signed interval has at most $5K$ terms. The part off the incidence set costs at most $K/Z$ by the geometric sum formula and total mass at most one. There are at most $20V^5$ centers. After summing the witness inequality and multiplying by $V$ the covered squares cost at most $480V^8n^2K/Z\le n^2K/2$. The number of discarded steps is therefore at most $8V^2(2V)(2n^2/V^{10})/(nK)=16H/V^7$. This leaves at least $H/Z$ steps with the required incidence. The marginal bound is $V^{20}/n\le Z/n$. The law is the same on every retained step.

## Q8. The finite incidence lemma and 2001-step alignment

We now prove the incidence lemma used in Q6 and apply its large-dimensional case to Q7. The proof uses a single tuple of $d+2$ labelled steps and their common witnesses. A short congruence covering handles all linear relations simultaneously. The quantitative form is used with $d=3$ in Q6 and $d=1999$ here. Write $\|x\|=\min_{m\in\mathbb Z}|x-m|$.

### Finite incidence lemma

Let $1\le H\le N$ be integers, let $Z,G\ge1$, and let $E\ge0$. Suppose every positive integer at most $2N$ has at most $Z$ divisors. Take $S\subseteq[-H,H]\cap\mathbb Z$ with $H\le Z|S|$, and associate a real $\theta_t$ to each $t\in S$. A finite set of atoms $w$ has nonnegative masses summing to at most one. Each atom has an integer $r(w)\in[-N,N]$, a real $\phi(w)$, and a supported set $P(w)\subseteq S$. Assume

* the total mass at any given $r$ is at most $Z/N$,
* the total mass supporting each $t$ is at least $1/Z$,
* $\|t\phi(w)-r(w)\theta_t\|\le E$ whenever $t\in P(w)$.

For integers $d\ge3$ and $D,R\ge1$ put $L=128Z^3(2Z)^d$. The scale conditions are
$$
\begin{aligned}
& HR\le R^d,\qquad 4(12Z^2)^d\le R,\qquad ZL\le D,\qquad16D\le N,\\
&4Z^3(2H/G+1)\le H,\qquad
8192D^2\cdot6(d+1)G^2RE\le1.
\end{aligned}
$$
Then there are a positive integer $Q_1\le8DG^2$, a real $\alpha_1$ and a subset $I\subseteq S$ such that
$$
 |I|\ge H/(8D^2G),\qquad
 \|Q_1\theta_t-\alpha_1t\|\le6144(d+1)D^2G^3 E/N
 \quad(t\in I).
$$
The sets $P(w)$ may use any further restrictions. In particular one can keep only the edges of a prescribed graph. The proof of the lemma follows.

### Short congruence representatives

Take an integer box $[-H,H]$, two fixed steps $a\ne0,t$ in the box, and $d\ge3$ remaining steps $x_1,\ldots,x_d$ in the box. Let $g=\gcd(a,t)$ and $b=|a|/g$. Let $R$ be a positive integer with $HR\le R^d$. Apart from at most $2(6H)^d/R$ choices of $x$, every $g r$ modulo $a$ is a linear combination of $t,x_1,\ldots,x_d$ with coefficients at most $gR$ in absolute value. This statement is uniform in the two anchors. It concerns the entire integer box, before passing to a sparse subset of tuples.

Write $u=t/g$, a unit modulo $b$. For each $b$th root $z$ set $J(z)=|\sum_{v=0}^{R-1}z^v|^2$ and
$$
 W_x(z)=J(z^u)\prod_i J(z^{x_i}).
$$
If $\sum_{z\ne1} W_x(z)< R^{2(d+1)}$, all residues occur as differences of bounded combinations of $u,x_1,\ldots,x_d$ modulo $b$. Indeed $\sum_z z^{-r}W_x(z)$ counts the pairs with difference $r$ modulo $b$, with weight $b$ per pair. If the residue were missing, the nontrivial terms would have to cancel the term at $1$. Explicitly, if the difference coefficients are $w_0,w_1,\ldots,w_d$ with $|w_i|<R$, the signed linear combination $w_0t+\sum_i gw_i x_i$ represents $gr$ modulo $a$. Its coefficient bound is $gR$.

For a root of order $\ell$, the $\ell$th-root sum of $J$ is at most $R(R+\ell)$. Orthogonality reduces this to pairs of indices in one congruence class, with at most $1+R/\ell$ partners per index, each pair counted $\ell$ times. The map from the signed box into the product of the $\ell$th roots and the quotient indices, $j\mapsto(z^j,\lfloor(j+H)/\ell\rfloor)$, is injective. Consequently
$$
 \sum_{|j|\le H}J(z^j)\le (3H/\ell)R(R+\ell)\le 6HR^2/\min(R,\ell).
$$
For $z\ne1$ the unit hypothesis gives $J(z^u)\le\min(R,\ell)^2$ by discarding complete periods. Set $A=R^{2(d+1)}(6H)^d$. At $\ell>R$ the sum of $W_x(z)$ over the box is at most $A/R^d$. At $1<\ell\le R$ it is at most $A/(R^2\ell)$ since $d\ge3$. There are at most $\ell$ roots per order and at most $b$ roots in all. Thus the sum over nontrivial roots and the box is bounded by $2A/R$, proving the exception count.

Theorems in the new modules through [coverage_gcd](Unconditional773/Lattice.lean#L969) prove this, including positive and negative anchors. The case $b=1$ is included.

### Simultaneous linear precision

Assume $s\subseteq[-N,N]\cap\mathbb Z$, $N\le D|s|$, $16D\le N$, $D$ a positive integer. For every positive integer spacing $m$ with $8Dm\le N$, translate $s$ by $0,m,\ldots,(8D-1)m$. These translates cannot all be disjoint since there are at least $8N$ pairs and at most $4N+1$ possible destinations. Thus a difference between elements of $s$ is $l_m m$ with $1\le l_m\le8D$. Fix $q=l_1$ before choosing the tested phase.

If $\|r\beta\|\le\eta$ for all $r\in s$ and $1024D^2\eta\le1$, write $q\beta=k+\rho$ with $|\rho|\le2\eta$. Then $\|l_m m\rho\|\le16D\eta$ for every allowed $m$. Induction gives $|m\rho|\le16D\eta$. Indeed the preceding bound implies $|m\rho|\le18D\eta$ at the next step. Multiplying by $l_m$ still leaves magnitude at most $144D^2\eta$, so the nearest integer is zero. This verifies the induction including the first and last spacing. At $m=\lfloor N/(8D)\rfloor\ge N/(16D)$ we obtain $\|q\beta\|\le256D^2\eta/N$. This is [simultaneous_linear](Unconditional773/Lattice.lean#L7).

### Aligning one tuple

Use $a$ as first anchor and index the other $d+1$ steps by $i$. Write them as $t_i$, and their phases as $\theta_i$. Suppose $|t_i|\le W|a|$, $W\ge1$, and for every $r\in s$ a common $\phi$ satisfies $\|a\phi-r\theta_0\|\le E$ and $\|t_i\phi-r\theta_i\|\le E$ for all $i$. Define $\beta_i=\theta_i-t_i\theta_0/a$. For every $v$ with $|v_i|\le3gR$ and $a\mid v\cdot t$, subtract $(v\cdot t)/a$ times the first congruence. This gives $\|r v\cdot\beta\|\le\eta$ with $\eta=6(d+1)gRWE$. By simultaneous precision the **same** $q$ works for all such relations, with error $\delta=256D^2\eta/N$.

Choose bounded representatives $v(n)$ of $gn$ depending only on $n\bmod |a|$, with $v(0)=0$, and let $F(n)=q v(n)\cdot\beta$. Then
$$
 \|F(n+1)-F(n)-F(1)\|\le\delta,
 \qquad \|F(n+l t_i)-F(n)-lgq\beta_i\|\le\delta\quad(0\le l\le R).
$$
Both relations use coefficients bounded by $3gR$. The first, telescoped through the positive period $|a|$ starting at $0$, implies $\||a|F(1)\|\le |a|\delta$, so a rational $c$ with $ac\in\mathbb Z$ satisfies $|F(1)-c|\le\delta$. Reducing $n$ to the standard representative gives $\|F(n)-nc\|\le2|a|\delta$ for every signed $n$.

In the finite lemma the choice $W=G$ and the anchor bounds $g\le G$, $1\le |a|\le H\le N$ guarantee both smallness requirements. Indeed $8192D^2\eta\le1$, hence $1024D^2\eta\le1$ and $32|a|\delta\le1$. No extra powers of $R$ or $d$ enter the coordinate argument.

For each $0\le k\le|a|R$, write $k=lR+j$ with $l\le |a|$ and $0\le j<R$. Iterating the second relation $l$ times with increments $R$, then using the remainder $j$, gives $\|k(gq\beta_i-t_i c)\|\le4|a|\delta$. When $32|a|\delta\le1$, no nearest integer changes after subtracting $k$ times the nearest integer for $k=1$. An induction through all $k$ gives $\|gq\beta_i-t_i c\|\le4\delta/R$. With $Q=gq$ and $\alpha=gq\theta_0/a+c$ this is the desired alignment. At the first anchor the error is exactly zero modulo one.

The theorem [align_tuple](Unconditional773/Lattice.lean#L416) gives this statement at the stated precision. The factor $R$ cancels entirely in $4\delta/R$.

### Dense sets of aligned steps

The incidence law may have arbitrary finite support. It assigns mass at most one in all and at most $Z/N$ over each spatial integer in $[-N,N]$. Let $S\subseteq[-H,H]$ have size at least $H/Z$. Each step is supported on at least $1/Z$ of the mass. First restrict to atoms whose supported sets have size at least $|S|/(2Z)$. If their mass is $m$, the sum of all incidence masses lies between $|S|/Z$ and $m|S|+|S|/(2Z)$, hence $m\ge1/(2Z)$.

Choose the first anchor $a$ with $H\le G|a|$. There are at most $2H/G+1$ failures. Next choose $t$ with $\gcd(a,t)\le G$. If $|a|$ has at most $Z$ divisors, there are at most $Z(2H/G+1)$ failures. Both discard bounds are at most $|S|/(4Z)$ under the numerical condition in [Parameters](Unconditional773/Lattice.lean#L1699). Each anchor can still be chosen from at least $|S|/(4Z)$ steps at every retained atom. At each selection the average mass per available label is therefore at least the current mass divided by $4Z$. Averaging successively leaves mass at least $1/X$, where $X=2Z(4Z)^2$, on atoms supporting these anchors. The proof in [choose_anchors](Unconditional773/Lattice.lean#L1303) uses no assumptions about independence.

At an atom with $s$ supported steps, at most $2(6H)^d/R\le s^d/2$ continuations fail the covering condition since $6H\le12Z^2s$ and $4(12Z^2)^d\le R$. Thus [popular_covers](Unconditional773/Lattice.lean#L1404) finds at least $|S|^d/L$ covering continuations with common mass at least $1/L$ each, where $L=2X\cdot 2(2Z)^d$. Indeed the total common mass over these tuples is at least $|S|^d/(2X(2Z)^d)=2|S|^d/L$. The tuples below threshold carry at most $|S|^d/L$ between them, and each tuple has mass at most one. The marginal bound gives at least $N/(ZL)\ge N/D$ distinct spatial witnesses for each retained tuple. For a fixed spatial integer choose any atom contributing to that tuple over this integer. Its single $\phi$ witnesses all the coordinates, even when the marginal has many atoms.

Pigeonhole the common integer $Q\le8Dg$ from the tuple estimate. If two candidate slopes differ by $x$, then $xa=m$ is integral and $xt$ differs from an integer $n$ by at most $8\delta/R$. Hence $|mt-na|<1$, so $xt=n$ and $gx$ is integral. Multiplying through by $g$ therefore works for every tuple in the same class with the same new slope. If their coordinates occupy a subset $I$ of $S$, the class has at most $|I||S|^{d-1}$ members. [recover_finite](Unconditional773/Lattice.lean#L1699) gives a denominator at most $8DG^2$, a set of at least $H/(8D^2G)$ steps, and error $6144(d+1)D^2G^3E/N$ at each step.

### Scales for 2001 steps

Write $n$ for the ambient root bound, $K=n^{1/1000}$, and $V=n^c$ for the incidence parameter called $Z$ in Q7. The result [recover_eventually](Unconditional773/Lattice.lean) applies for $0<c\le10^{-20}$. The spatial radius here is $N=2n$, the integer step radius is $H=\lceil400(2n^{999/1000})\rceil$, and $d=1999$, giving 2001 steps. Use $Z=V^2$, $G=Z^4$, $D=\lceil Z^{4010}\rceil$, $R=\lceil n^{3/4000}\rceil$. The proof checks $Z^{9000}\le R$, $Z^{9000}R\le K$ and $n\le R^{1998}$ eventually, then accounts for every integer rounding and all constants. For initial step count $2n^{999/1000}/V$, marginal bound $V/n$, error $V/K$ and incidence lower bound $1/V$ per step, the output denominator is at most $V^{20000}$, the output step count is at least $2n^{999/1000}/V^{20000}$ and the alignment error at each output step is at most $V^{20000}/(Kn)$.

For the numerical checks, take $V\ge10^8$ and $R\le H\le n$. All these inequalities hold eventually since $c$ is fixed and positive. The divisor bound for $m\le4n$ follows by applying the ordinary divisor estimate with exponent $c$ at $2n$ and using $(2n)^c\le V^2$. The initial step count covers $H/Z$ since $H\le801n^{999/1000}$, and $V/n\le Z/(2n)$. Next $4Z^3(2H/G+1)\le12H/Z\le H$ by $Z^4\le H$. For $d=1999$ we have
$$
  ZL\le Z^{4003}\le D\le Z^{4011},\qquad
  4(12Z^2)^d\le Z^{5998},\qquad16D\le Z^{4012}\le R.
$$
To see the remaining size conditions use
$2c\cdot9000+3/4000<1/1000$,
$1998\cdot3/4000>1$, and
$n^{3/4000}\le R\le2n^{3/4000}$. The resulting bounds give $R^{1998}\ge n\ge H$ and
$$
 10^8 D^2G^3V\le Z^{8036}\le Z^{9000},\qquad
 Z^{9000}R\le K.
$$
In particular $8192\cdot6\cdot2000=98304000<10^8$ verifies the error condition for $E=V/K$. Both losses $8DG^2,8D^2G$ and the inverse-product error coefficient are bounded by $Z^{9000}\le V^{20000}$. Finally $H\ge 2n^{999/1000}$, as required to convert the output step count.

### Conclusion of the inverse estimate

Return to the parameters of Q7, so the preceding specialization uses $c=100u$.

**Returning to the original signal.** Apply the 2001-step lemma to obtain $Q\le Y$, $\alpha$ and a set of at least $H/Y$ of the same steps with $\|Q\theta_t-\alpha t\|\le Y/(Kn)$. Then $\xi-(\alpha/Q)kt$ admits multiplier $dQ\le Y^2$ with error $\le3Y^2/n$. Use the cover with $D=Y^2,E=3Y^2$, hence at most $60Y^8$ centers. This time use the original signal in both terms, so the loss vanishes. For $\omega=\alpha/Q$, twisting $a(x)$ by $e(-\omega x^2/2)$ reduces each sum over shifts at $\omega s+\rho$ to a fixed-offset sum. Finite Parseval bounds that sum by $nB^2$ whenever all real wave inner products are at most $B$. The arbitrary real constant in the wave exactly accounts for the argument of a complex coefficient. To see this, write $g(x)=a(x)e(-\omega x^2/2)$. The ambiguity modulus is unchanged if the frequency $\omega s+\rho$ for $a$ is replaced by $\rho$ for $g$. The Fourier transform in $s$ of the latter sum is the product of the transform of $g$ and the conjugate transform of $g(x)e(\rho x)$. The first factor is bounded by $B$ through the wave condition. Parseval on a period larger than $4n$ gives the claimed estimate from the second factor.

For clarity, each retained pair supplies magnitude at least $n/V$ and hence, after rounding at scale $1/(nY^2)$, at least $n/(2Y)$. There are at least $(H/Y)(K/V)\ge 2n/Y^2$ pairs. Each nonzero product has at most $2V\le2Y$ representations. Summing the squares over all centers and shifts gives
$$
          n^3/(4Y^5)\ \le\ 60Y^8 nB^2 .
$$
For $B=n/Y^{10}$ this fails once $Y^7>240$. This proves bias_of_progressions for every loss exponent at least $100\cdot20000\cdot10u$ provided $100u\le10^{-20}$. At $u=10^{31}b$ these losses suffice for the required $10^{48}b$.

## B. A common positive model

The proof uses finite residue rings and finite averages of rotations. All estimates below use the integer sample directly. Section B.9 states the precise scope of the formal theorem.

### B.1. Sample and conclusions

Use $e(t)=\exp(2\pi i t)$ and write $\|t\|_{\mathbb T}$ for the distance to the nearest integer. Throughout this appendix,
$$
 R=N^{10^{-12}},\qquad K=N^{1/1000},\qquad H=2N^{999/1000},\qquad KH=2N .
$$
Take independent uniform samples from
$$
 \begin{split}
 \Gamma={}&\{\gamma=k+ij\in\mathbb Z[i]:
 K\le|\gamma|<2K,\ \gcd(k,j)=1,\ j\ne0,\ k\ne j,\ k\ne-j\},\\
 \Lambda={}&\{\lambda=h+ib\in\mathbb Z[i]:|\lambda|\le H\}.
 \end{split}
$$
Write $E$ for this expectation. Identify the plane with $\mathbb C$ and put
$$
 Z=\bar\gamma\lambda=(kh+jb,kb-jh),\quad
 W=\gamma\lambda=(kh-jb,kb+jh),\quad
 \nu(x,y)=x^2+y^2,\quad n=\nu(Z)=\nu(W).
$$
In particular $0\le n\le16N^2$. Conjugating $\gamma$ interchanges $Z,W$ and preserves the sample.

A complex atom is
$$
 A(x,y)=1_C(x,y)e(a x^2+b_0 y^2+\ell x+\mu y),
 \qquad C=[1,N]^2\ \text{or}\ C=\mathbb R^2 .
$$
The real coefficients can be arbitrary. For all sufficiently large $N$ there is a common assignment $A\mapsto A^\sharp$, depending only on the individual atom and $N$, satisfying
$$
 |A^\sharp|\le1,\qquad 1^\sharp=1,\qquad
 (\bar A)^\sharp=\overline{A^\sharp},
$$
$$
 \left|E A(Z)\overline{B(W)}
       - E A^\sharp(Z)\overline{B^\sharp(Z)}\right|
 \le 3/R .                                                     \tag{B.1}
$$
Here $A$ includes its given coefficients and cut, and conjugation negates its coefficients. The construction works on all integer inputs, including the origin.

In particular, for any finite linear combination $F=\sum_i w_i A_i$ put $L=\sum_i|w_i|$ and $F^\sharp=\sum_i w_i A_i^\sharp$. Using the constant atom in (B.1) gives $|EF(Z)-EF^\sharp(Z)|\le 3L/R$. Both means have modulus at most $L$. Thus
$$
 E F(Z)\overline{F(W)}
 \ \ge\ E|F^\sharp(Z)|^2-3L^2/R
 \ \ge\ |EF(Z)|^2-9L^2/R .                                    \tag{B.2}
$$
The first quantity is real by exchangeability. The same images are used for all pairs in this expansion. Section B.9 gives the real tensor formulation with both budgets arbitrary.

We record elementary size estimates used throughout. For large $N$,
$$
 |\Gamma|\ge K^2/(4R),\quad |\Lambda|\ge H^2/4,\quad
 |\Gamma||\Lambda|\ge N^2/(4R).                               \tag{B.3}
$$
For example, use $K\le k\le5K/4$, $K/4\le j\le K/2$. The count removed by common divisors $a\ge2$ is at most $(K/4)^2\sum_{a\ge2}a^{-2}+O(K\log K)$ by summing $(K/(4a)+1)^2$ up to $2K$. The sum of inverse squares here is at most $3/4$. The lift bound follows by including the integer square of radius $\lfloor H/2\rfloor$. We will also use $\tau(v)\le R$ for every $1\le v\le16N^2$, where $\tau$ counts positive divisors. For $\epsilon=10^{-12}/4$, each large prime $p$ satisfies $a+1\le2^a\le p^{a\epsilon}$. For the finitely many smaller primes the supremum of $(a+1)p^{-a\epsilon}$ is finite. Multiplication proves the required eventual estimate.

### B.2. Detection and the two rational tests

Write $\alpha\in\mathcal A_s(C)$ when some integer $1\le q\le R^C$ satisfies
$$
 \|q\alpha\|_{\mathbb T}\le R^C/N^s .
$$
This is a bound on the numerator error. It implies an approximation to $\alpha$ with error at most $R^C/(qN^s)$. An atom is retained when
$$
 b_0-a\in\mathcal A_2(10000),\qquad
 \ell,\mu\in\mathcal A_1(10000).
$$
For two atoms with leading coefficients $a,a'$ write $\xi=a-a'$. Their anchors are called close if $\xi\in\mathcal A_2(220000)$.

**Detection lemma.** If $E_\gamma|E_\lambda A(Z)\overline{B(W)}|>R^{-1}$, then both atoms are retained and $\xi\in\mathcal A_2(10000)$. We prove this also for phases including $cxy$ and convex cuts, adding $c\in\mathcal A_2(10000)$ to retention.

#### A quadratic sum on an interval

Let $V$ be one of the fixed positive powers of $R$ below and $V^{10}\le T\le 10N$. On an interval of at most $T$ consecutive integers, a sum of $e(\alpha t^2+\beta t+c)$ of modulus at least $T/V$ implies
$$
 1\le q\le 2V^3,\qquad \|q\alpha\|_{\mathbb T}\le4V^3/T^2.       \tag{B.4}
$$
Indeed, squaring and grouping by the lag bounds the square by
$$
 T+2\sum_{1\le l\le T}\min(T,\|2l\alpha\|_{\mathbb T}^{-1}),
$$
using $T$ when the distance vanishes. A translation of the interval changes only the linear and constant terms. Pigeonholing gives coprime $u,v$ with $1\le v\le D=\lfloor T^2/V^3\rfloor$ and $|2\alpha-u/v|\le1/(vD)$. All the points $2l\alpha$ are within $T/(vD)<1/(4v)$ of $lu/v$. On a block of at most $v$ successive lags the grid points are distinct. Grouping them by distance from zero gives the bound $O(T+v\log(2v))$ for the block. If $v>V^3$, then
$$
 (1+T/v)(T+v\log(2v))=o(T^2/V^2)
$$
uniformly, by $v\le D$, $T\ge V^{10}$ and $\log(20N)=o(V)$. This contradicts the assumed size. Take $q=2v$.

#### Interpolation along three directions

Suppose a quadratic polynomial $P(k,j)$ is within $\eta$ of an integer at at least $K^2/U$ points of $[-2K,2K]^2\cap\mathbb Z^2$, with $1000U\le K$, $U$ tending to infinity and $K^8\eta\le1$. For each of the three leading coefficients in the directions $(1,0),(0,1),(1,1)$ there is an integer $1\le d\le U^4$ such that
$$
 \|d\alpha\|_{\mathbb T}\le U^8\eta/K^2 .                       \tag{B.5}
$$
To see this, fix a line in that direction containing at least $K/(9U)$ good points. There are at most $9K$ possible lines in any of the three directions. Use one coordinate as the integer parameter, of range at most $4K$. Among the ordered good parameters there are three of span $O(U)$, by averaging the spans of disjoint consecutive triples. There are also three with successive gaps $\gg K/U$, using the first, middle and last.

For a triple $t_1<t_2<t_3$ take the integer linear combination of values with multipliers $t_3-t_2,t_1-t_3,t_2-t_1$. The lower degrees cancel and the quadratic coefficient is multiplied by $d=(t_2-t_1)(t_3-t_2)(t_3-t_1)$. For the short and long triples respectively write $d\alpha=a+r$, $d'\alpha=a'+r'$ with integer $a,a'$. Then $d\ll U^3$, $|r|\ll U\eta$, $(K/U)^3\ll d'\ll K^3$, $|r'|\ll K\eta$. The integer $d'r-dr'$ has absolute value $O((K^3U+U^3K)\eta)<1$, so $|r|=d|r'|/d'\ll U^6\eta/K^2$. This gives (B.5). For the mixed coefficient subtract the horizontal and vertical leading coefficients from the diagonal one and multiply the three denominators. Each quadratic coefficient therefore admits a multiplier at most $U^{40}$ with error at most $U^{40}\eta/K^2$. For a linear form use a close pair and a distant pair on a row and on a column. The respective differences are $O(U)$ and $\gg K/U$, both errors at most $2\eta$. The same integer comparison gives error $O(U^2\eta/K)$ and multiplier $O(U)$, within the bounds $U^{40}\eta/K$ and $U^{40}$. We use $K^{10}\eta\le1$ in this application.

#### Application to the lift

For fixed $\gamma$ the two cuts pull back to convex conditions on the lift. The disk and these two conditions have interval sections in all three directions, including any endpoint convention. Write $S_\gamma$ for the unnormalized lift sum. The detection hypothesis gives at least $|\Gamma|/(2R)$ slopes with $|S_\gamma|\ge H^2/(8R)$. Indeed the other slopes contribute at most $|\Lambda|/(2R)$ apiece and all slopes contribute at most $|\Lambda|$. By (B.3) the selected set contains at least $K^2/R^5$ slopes.

Write the lift phase as $A_0 h^2+B_0 hb+C_0 b^2+L_0 h+M_0 b$. In each direction there are at most $5H$ lines, so some section has a sum of modulus at least $4H/R^3$ for large $R$. Apply (B.4) with $T=4H$, $V=R^3$ in each direction. Multiplying the three denominators gives a common $1\le q\le(2R^9)^3\le R^{30}$ for $A_0,C_0,A_0+B_0+C_0$. The three quantities $qA_0,qB_0,qC_0$ have errors at most $R^{32}/H^2$ by subtracting the pure terms.

Shift the horizontal section by $q$. On its original parameters, the phase difference is within $4R^{32}/H$ modulo one of $qL_0$, since $|h|,|b|\le H$ and $q\le H$. In detail, the remaining terms are $(2h+q)qA_0+bqB_0$. The original and shifted interval sums differ by at most $2q$. Hence
$$
 (4H/R^3)|e(qL_0)-1|\le2q+4H\cdot 8\cdot 4R^{32}/H.
$$
Using $4\|x\|_{\mathbb T}\le |e(x)-1|$ gives $\|qL_0\|_{\mathbb T}\le R^{70}/H$. The vertical section gives the same bound for $M_0$. Comparing shifts here uses the actual polynomial on the entire line. Only the original interval comes from the cut.

Pigeonholing $q$ leaves at least $K^2/R^{40}$ slopes with one common multiplier. With primes indicating the coefficients of the second atom, the five lift coefficients are
$$
 \begin{split}
 A_0&=(a-a')k^2+(b_0-b'_0)j^2-(c+c')kj,\\
 C_0&=(b_0-b'_0)k^2+(a-a')j^2+(c+c')kj,\\
 B_0&=(c-c')(k^2-j^2)+2(a+a'-b_0-b'_0)kj,\\
 L_0&=(\ell-\ell')k-(\mu+\mu')j,\\
 M_0&=(\mu-\mu')k+(\ell+\ell')j .
 \end{split}
$$
Apply the interpolation estimates to the coefficients multiplied by $q$, with $U=R^{40}$ and $\eta=R^{70}/H^s$ for degree $s$. The hypotheses hold because $K=R^{10^9}$ and $H=2R^{999\cdot10^9}$. The additional multiplier costs at most $R^{1600}$ and the resulting numerator error is at most $R^{1670}/(KH)^s$. Thus all displayed slope coefficients belong to $\mathcal A_s(1800)$. To recover the internal quadratic differences use the two combinations
$$
 a-b_0=\tfrac14\big[2(a+a'-b_0-b'_0)+2(a-a')-2(b_0-b'_0)\big],
$$
and the same expression with the last two signs reversed for $a'-b'_0$. Recover $c,c',\ell,\ell',\mu,\mu'$ by half sums or differences. Multiplying at most three denominators and the factor 4 costs at most $R^{7200}$, as does the resulting numerator error factor. This proves detection.

### B.3. Fixed atomwise choices

For a discarded atom set $A^\sharp=0$. For a retained atom choose integer approximations from the retention tests separately for $b_0-a,\ell,\mu$. Choose for a positive argument first, negate the numerator for its negative, and take $0/1$ at zero. Denote the resulting rationals by $\alpha,\beta,\chi$. Put $d_A$ equal to the product of their three denominators. In particular $1\le d_A\le R^{30000}$. Write
$$
 \begin{split}
 f_A(x,y)&=e(\alpha y^2+\beta x+\chi y),\\
 U_A(x,y)&=1_C(x,y)e\big((b_0-a-\alpha)y^2+(\ell-\beta)x+(\mu-\chi)y\big).
 \end{split}
$$
On the integer plane,
$$
 A(z)=e(a\nu(z))\,U_A(z) f_A(z).
$$
The residue factor $f_A$ has period $d_A$ in both integer coordinates. The real remainder $U_A$ is defined on the entire real plane, with the original cut. Its quadratic coefficient has absolute value at most $R^{10000}/N^2$ and its two linear coefficients at most $R^{10000}/N$. We call such remainders small. The assignment will take the form
$$
 A^\sharp(z)=e(a\nu(z))\, (P U_A)(z)\,(Q_A f_A)(z).               \tag{B.6}
$$
The real operator $P$ is the same finite convex combination of rotations for all atoms. The arithmetic operation $Q_A$ is fixed by $d_A$ and the input alone. Both act by genuine probability averages. Their definitions below include the case of zero input. Each retained image is bounded by one and conjugation is respected because the denominators, cuts and averaging rules agree for opposite signs. The constant atom on the whole plane is retained and has image one.

### B.4. Discrete angular and periodic estimates

For $D\ge1$ let $\mathbb E_D$ choose the slope uniformly modulo $D$ subject to $\gcd(k,j,D)=1$, and the lift independently uniformly modulo $D$. The full number of choices is
$$
 T_D=D^4\prod_{p\mid D}(1-p^{-2}),
$$
by counting modulo each prime power. We establish the following estimates with one common angular law. For a test $G$ of modulus at most one with period $1\le D\le R^{300100}$ in the four integer variables,
$$
 |E G-\mathbb E_D G|\le R^{-210}.                              \tag{B.7}
$$
For small $U,V$ and $|\delta|\le R^{220000}/N^2$ put
$$
 Y=e(\delta n) U(Z)\overline{V(W)},\qquad
 Y_P=e(\delta n)(P U)(Z)\overline{(P V)(Z)} .
$$
Then
$$
 \begin{split}
 |E Y-E Y_P|&\le R^{-200},\\
 |E(GY)-(EG)(EY)|,\quad |E(GY_P)-(EG)(EY_P)|&\le R^{-200}.
 \end{split}                                                   \tag{B.8}
$$

We give the estimates in detail to specify the uniformity. Let $\epsilon=R^{-300}$ and $A_*=R^{250000}$. In one plane use the max norm, a square of radius $B\ge1$, and a test bounded by one, with convex nonzero set in the square and Lipschitz constant $A_*/B$ there. A translation along a row by distance at most one costs at most two boundary terms plus the number of row points times $A_*/B$. Any open or closed interval of support satisfies this bound. A horizontal shear $x\mapsto x+ty$, $|t|\le1$, consists on each row of an integer shift and a fractional shift. The integer shift reindexes the sum exactly when values off the support are zero. Summing over rows gives error at most $300000BA_*$, also for a vertical shear. For instance, on boxes of radius between $4B$ and $256B$ there are at most $513B$ terms per row and $513B$ rows. Nonzero terms after the shifts stay in the box because $|y|\le B$ and the horizontal displacement is at most $B$.

A rotation with cosine $c\ge0$ and sine $s$ is the product of the three horizontal, vertical, horizontal shears with parameters $-s/(1+c),s,-s/(1+c)$. For $c<0$ use the exact symmetry of sign reversal. Each precomposition by one shear changes the admissible parameters to $2B,4A_*$, so a box of radius between $32B$ and $256B$ suffices and the cost is at most $30000000 BA_*$. For a centered periodic multiplier bounded by two, average its translates over both residues modulo $D$. They sum to zero. Moving each shift onto the real window and telescoping one coordinate at a time costs at most $1200000 D B A_*$.

For the primitive slope condition extend a centered multiplier on primitive classes to zero elsewhere. Under multiplication of the argument by an integer $c_0$ its mean is still zero, by permutation when $\gcd(c_0,D)=1$ and by vanishing otherwise. Insert $\sum_{c_0\mid k,\ c_0\mid j}\mu_{\rm M}(c_0)$ for primitivity off the origin, where $\mu_{\rm M}$ is the Möbius function. In the annulus use the difference of the two open disks with the same upper limit $\lfloor2K\rfloor$ on $c_0$. The origin cancels exactly. The three excluded lines contain no primitive points in this annulus once $K\ge8$. At scale $2K/c_0$ the window has the same parameter $A_*$, so the cost gains only a factor at most $1+\log(2K)$. No primitivity condition is used in the lift disk.

For each of the slope and lift sums the unnormalized error is at most $10^9 R^{300100}R^{250000} B_0 R^3$, with $B_0=K$ or $H/2$, using $1+\log(2K)\le R^3$. The sample has at least $B_0^2/(4R)$ points in the corresponding variable and $B_0\ge R^{1000000}$ eventually. Thus every normalized error just described is at most $\epsilon$.

For a product of the indicated phases with fixed turns of the input or output, all cuts are convex on either variable separately after fixing its partner. To see the Lipschitz bound, put $M=R^{220000}$ and absorb the radial twist into the first phase. The two square coefficients are bounded by $2M/N^2$ and the linear coefficients by $M/N$. On the square of radius $64N$ a squared coordinate changes by at most $128N$ times the distance. Thus the polynomial changes by at most $514M/N$ times the distance. Plane multiplication by the fixed partner followed by a turn stretches distances by at most $16(H/2)$ or $16K$, respectively. This includes a previously turned partner. The stretch bound times the radius of the varying disk is at most $64N$. Using $|e(x)-e(y)|\le8|x-y|$ for the two phases gives Lipschitz parameter at most $10^6 M\le A_*$. Centering a periodic test first in the lift and then in the primitive slope gives
$$
 |E(GY)-(\mathbb E_D G)(EY)|\le2\epsilon
$$
for any such separately controlled $Y$. Indeed the first centered factor has lift mean zero for each slope, and the second is the lift mean minus the primitive slope mean of that function. The same applies to the constant real test. Consequently (B.7) holds and decorrelation with the empirical $EG$ costs at most $4\epsilon$. Positive finite averages preserve the estimates.

To choose the common angular law, take $M_0=\lceil2/\epsilon\rceil$ and, independently for every slope $\gamma\in\Gamma$, choose $j_\gamma$ uniformly in $\{0,\dots,M_0-1\}$. Let $v$ be the product of $(\gamma/|\gamma|)^{j_\gamma}$ over those slopes. Multiplying $v$ by any one factor $\gamma/|\gamma|$ changes the expectation of any test bounded by one by at most $2/M_0$, by telescoping. Set $(P U)(z)=\mathbb E_v U(v^2 z)$.

For two independent draws $u,v$, the input and output turns $u^2,v^2$ are realized by the separate rotations $\gamma\mapsto(v/u)\gamma$ and $\lambda\mapsto(vu)\lambda$. These rotations change the empirical mean of $Y$ by at most $2\epsilon$ and preserve the radial factor. After averaging over $u,v$, replace $W$ by $Z$ inside the second projected test at cost at most $\epsilon$ on each label, since $W=(\gamma/|\gamma|)^2 Z$. This gives (B.8). The possibly very large cardinality of the law incurs no loss at any step.

### B.5. Arithmetic averaging on finite norm fibers

For $d>1$ and $n>0$, denote by $u_d(n)$ the entire part of $n$ supported on the primes of $d$. For a fixed positive integer $u$, write $\mathcal S(d,u)$ for the condition
$$
 \text{every prime of }u\text{ divides }d,\qquad
 n=u c,\quad \gcd(c,d)=1.                                      \tag{B.9}
$$
It is equivalent to $n>0$ and $u=u_d(n)$, and is determined by $n\bmod du$. Indeed $u\mid n$ can be tested there and then $c\bmod d$ is fixed. If $e\mid d$ and $e>1$, then $u_e(n)\mid u_d(n)$. Any divisor of $n$ supported on the primes of $d$ divides $u_d(n)$.

#### Definition and change of precision

For an even positive integer $B$ define
$$
 \mathcal F_B(z)=\{w\in(\mathbb Z/B)^2:
    w\equiv z\bmod 2,\quad \nu(w)\equiv\nu(z)\bmod B\}.
$$
The uniform average of an integer-plane test $f$ over this set is denoted by $Q_B f(z)$ whenever the period of $f$ divides $B$. The set contains the residue of $z$. For the individual atom put $e_A=2d_A$. At $n=\nu(z)>0$ set $a_*=u_{e_A}(n)$ and
$$
       (Q_A f_A)(z)=Q_{\,4(e_Aa_*)^2} f_A(z).
$$
At the origin set $(Q_A f_A)(0)=f_A(0)$. The averaging rule is fixed for the atom without knowledge of any other denominator.

We need two invariances. Let $e$ be even, let $f$ have period dividing $e$, and suppose $n=\nu(z)>0$, $a_*=u_e(n)$. Write $b=4ea_*$.

1. If $B$ is divisible by $b$ and has only primes dividing $e$, the mean $Q_B f(z)$ depends only on $z\bmod2$ and $n\bmod b$.
2. For every multiple $B$ of $b$, including those with new prime factors, $Q_B f(z)=Q_b f(z)$.

For the first assertion take $n'=\nu(z')=n+4ea_*\Delta$ and $z'\equiv z\bmod2$. The polynomial $t\mapsto t+et^2$ permutes $\mathbb Z/B$. Indeed the difference at $t,t'$ is $(t-t')(1+e(t+t'))$ and the second factor is a unit. Since $n/a_*$ is a unit, solve
$$
 (n/a_*)(t+et^2)\equiv\Delta\pmod B .
$$
Multiplication by the unit $1+2et$ sends the first norm and parity fiber bijectively onto the second since $(1+2et)^2n\equiv n'\bmod B$. It fixes every coordinate modulo $e$ and thus preserves $f$.

For the second assertion first take $B$ supported on the primes of $e$. Average $f$ on the preimage of $\mathcal F_b(z)$ under reduction modulo $b$. Every point downstairs has $(B/b)^2$ lifts, so the average is $Q_b f(z)$. Partition the same set by the norm modulo $B$. Every nonempty piece is a fiber with the same mean $Q_B f(z)$ by the first assertion. Consequently these two means coincide. In general write $B=B_1B_2$ with $B_1=u_e(B)$ and $\gcd(B_2,e)=1$. Then $b\mid B_1$. Chinese remaindering factors the fiber into $\mathcal F_{B_1}(z)$ and the full norm fiber modulo the odd number $B_2$. The latter contains the reduction of $z$ and contributes the same multiplicity to numerator and denominator. This proves compatibility.

For a pair put
$$
 d=2d_A d_B,\qquad D_u=4du^2 .
$$
On $\mathcal S(d,u)$ each $4e_Au_{e_A}(n)$ and $4e_Bu_{e_B}(n)$ divides $4du$. If two inputs are congruent modulo $D_u$, both have the same stratum, the same parity and the same respective supported parts. Their projected residue values agree by the two invariances. In fact the same holds with $4du$ throughout. We retain the larger modulus for the estimates below. For every $m$ divisible by $du$, the two projected residue values also equal their averages over $\mathcal F_{4m^2}(Z)$, since $4m^2$ is a multiple of both required precisions.

#### Primitive matrix count

Fix an even $d$, a positive $u$ supported on its primes, and a positive multiple $m$ of $du$ with no other primes. Let $F(Z,W)$ be a function modulo $m$ supported where $\nu(Z)$ satisfies $\mathcal S(d,u)$. We compute its arithmetic expectation exactly. Put
$$
 C=\begin{pmatrix}p&r\\q&s\end{pmatrix}
  =\begin{pmatrix}k\\j\end{pmatrix}\begin{pmatrix}h&b\end{pmatrix},
 \quad Z=(p+s,r-q),\qquad W=(p-s,r+q).
$$
For an arbitrary matrix, $\nu(Z)-\nu(W)=4\det C$. The sample on the left of the next identity requires the column $(k,j)$ primitive modulo $m$. Set $L_m=4m^2$, and let $\mathcal C$ run over the nonempty classes in $(\mathbb Z/L_m)^2$ defined by common norm modulo $L_m$ and common vector modulo $2$. Then
$$
 \boxed{\displaystyle
 \mathbb E_m F(Z,W)=
 \frac{\varphi(m)}{4^3 m^3 T_m}
 \sum_{\mathcal C}\ \sum_{z,w\in\mathcal C} F(z,w).}              \tag{B.10}
$$
Here $F$ on the right uses reduction modulo $m$. In particular the class weight on a retained class is $\varphi(m)|\mathcal C|^2/(4^3m^3T_m)$. The arithmetic average on the left is always divided by the full $T_m$. There is no division by the frequency of the stratum.

To prove (B.10), fix a matrix modulo $m$ in the support and take any integer lifts of its entries. Put
$$
 g=\gcd(m,p,q,r,s),\qquad A=C/g .
$$
Since $g\mid \nu(Z)$, its prime support gives $g\mid u$. Hence $d\mid m/g$, so every prime of $m$ still divides $m/g$. The entries of $A$ generate the unit ideal modulo $m$. Otherwise a prime dividing them and $m$ would divide $m/g$ and contradict the defining gcd.

Write $A_1,A_2$ for the columns of $A$. Some $c=A_1+tA_2$ is primitive modulo $m$. To construct $t$, let $D$ be the gcd of $m$ and the two entries of $A_1$. Take $t$ equal to the part of $m$ supported away from the primes of $D$. At a prime dividing $D$ this coefficient is a unit and $A_2$ is nonzero modulo the prime. At every other prime dividing $m$ the first column already works and $t$ vanishes there. This proves primitivity. Complete $c$ to a determinant-one basis $c,c'$ over $\mathbb Z/m$ using Bézout.

For a primitive column $\gamma$, a column $v$ is a scalar multiple of $\gamma$ precisely when $\det(\gamma,v)=0$, with the scalar unique by the same basis argument. Thus counting presentations of $C$ amounts to counting primitive $\gamma$ that annihilate both columns under this determinant pairing. Write $\gamma=x c+y c'$. The condition on $g c$ gives $gy=0$ modulo $m$. Every such $y$ is a multiple of $m/g$ and thus vanishes at every prime of $m$. Primitivity of $\gamma$ is now equivalent to $x$ being a unit. The remaining condition on $g A_2$ is $gx\det A=0$. It follows that
$$
 \#\{\text{primitive presentations of } C\bmod m\}
    =\varphi(m)g\,1_{mg\mid\det C}.                              \tag{B.11}
$$
Here $gy=0$ has $g$ solutions and $m\mid g\det A$ is equivalent to $mg\mid\det C$. This last criterion is independent of the chosen lifts, as the following count also shows.

The lifts to matrices modulo $m^2$ have the form $C+mT$. Write
$$
 L_A(T)=\det(A_1,T_2)+\det(T_1,A_2).
$$
Then $\det(C+mT)\equiv\det C+mg L_A(T)\pmod{m^2}$. The linear form $L_A$ has exactly $m^3$ preimages of each residue. Indeed change variables to $T'_1=T_1+tT_2,T_2$. The form becomes $\det(c,T_2)+\det(T'_1,A_2)$, which fixes one coordinate of $T_2$ in the chosen basis and leaves the other three variables free. Hence
$$
 \#\{\text{lifts with determinant zero modulo }m^2\}
    =m^3 g\,1_{mg\mid\det C}.                                  \tag{B.12}
$$
Equations (B.11) and (B.12) have constant ratio on the support, including the equality after cross multiplication for empty fibers.

Sum over $C$ and lift further from $m^2$ to $4m^2$. There are $4^4$ lifts of every matrix. The map to $(Z,W)$ at that precision has image exactly the pairs with equal parity vector, since $2s=x-x'$ and $2q=y'-y$ for $Z=(x,y)$ and $W=(x',y')$. Each difference equation has exactly two solutions when solvable, and then $p,r$ are determined. Thus there are four preimages. The remaining condition is $\nu(Z)\equiv\nu(W)\pmod{4m^2}$. The ratio $\varphi(m)/m^3$, the lifting factor $4^{-4}$ and the multiplicity $4$ give (B.10) after dividing by $T_m$. In particular, retaining the vector modulo 2 is essential. This computation treats every prime in one argument.

#### One mask and one rational twist

Define
$$
 G_u=1_{\mathcal S(d,u)} f_A(Z)\overline{f_B(W)},\qquad
 J_u=1_{\mathcal S(d,u)}(Q_Af_A)(Z)\overline{(Q_B f_B)(Z)} .
$$
The events use $n=\nu(Z)$. Both functions have period $D_u$ and modulus at most one. If $u$ contains an outside prime both vanish. For any $q\ge1$ and any integer $a_0$,
$$
 \mathbb E_{qD_u}\big[e(a_0 n/q)G_u\big]
 =
 \mathbb E_{qD_u}\big[e(a_0 n/q)J_u\big].                       \tag{B.13}
$$
Indeed write $q=q_1q_2$ with $q_1$ supported on the primes of $d$, $\gcd(q_2,d)=1$. Put $m=q_1D_u$. The primitive sample modulo $m q_2$ is a Cartesian product and $T_{m q_2}=T_m T_{q_2}$. Hold fixed the sample modulo $q_2$. The rational twist now depends only on the remaining norm modulo $m$, by Chinese remaindering. Apply (B.10). On any class the twist and mask are constant. On a retained class, averaging the two independent residue factors produces their two class means, evaluated at any input in that class by precision compatibility. Thus the contribution for both products is the same class weight times the common twist times the product of those means, with the second mean conjugated. Finally average over the $T_{q_2}$ choices. This proves (B.13). Only the modulus $qD_u$ is needed for empirical transfer. The larger modulus inside (B.10) is entirely internal to the finite calculation.

### B.6. An empirical bound on large supported divisors

For every positive $d\le R^{80000}$ we have
$$
 \Pr\{n=0\ \text{or some }v\mid n\text{ supported on }d
                        \text{ satisfies }v>R^{100}\}
 \le R^{-3}.                                                    \tag{B.14}
$$
Here and below, support on $d$ refers to prime factors. We give a direct estimate on the integer sample. It permits the two empirical expressions to be truncated before the finite identity is used.

First, the number of integer points $z$ on $\nu(z)=s>0$ is at most $10\tau(s)^2$. To see this when a primitive point $w=(a,b)$ exists, both $a$ and $b$ are coprime to $s$. Group the points $z=(x,y)$ by the divisor
$$
 g_z=\gcd(s,\det(z,w)).
$$
Since $(xb-ya)(xb+ya)=s(b^2-y^2)$, we have $(s/g_z)\mid xb+ya$. If $z,z'$ have the same divisor, both cross products $(xb-ya)(x'b+y'a)$ and $(x'b-y'a)(xb+ya)$ are divisible by $s$. Subtraction gives $s\mid2ab\det(z,z')$, so $s\mid 2\det(z,z')$. With $z'$ fixed, the determinant thus has at most five possible values since its absolute value is at most $s$. The identity $\det(z,z')^2+(z\cdot z')^2=s^2$ gives at most two choices for the dot product. Together these determine the point, proving the bound $10\tau(s)$ when a primitive point exists. In the unrestricted case group by the common coordinate divisor $c=\gcd(x,y)$ and divide the point by $c$. There are at most $\tau(s)$ such divisors, and the new norm $s/c^2$ divides $s$ and has a primitive point in each nonempty group.

For a fixed positive common norm $n$, choose the slope norm dividing $n$. The lift norm is determined. The preceding bounds give at most $100\tau(n)^5\le100R^5$ labels. For a large supported divisor $v$ write $v=a t^2$ with $a$ squarefree, $t\ge1$. Then $a\mid d$ and $at>R^{50}$. With $M=16N^2$ the number of its positive multiples up to $M$ is bounded by
$$
 M/(at^2)\le M/(R^{50}t).
$$
Taking the union over $a\mid d$ and $1\le t\le M$ gives at most $\tau(d)M R^{-50}(1+\log M)$ possible positive norms. Multiplying by $100R^5$, dividing by (B.3), and using $1+\log M\le3R^3$ gives at most $19200 R^{-40}$ probability. The zero norm requires $\lambda=0$ and contributes at most $4/H^2$. Their sum is at most $R^{-3}$ for large $N$. This proves (B.14).

For the pair of atoms there are at most $\lfloor R^{100}\rfloor$ retained masks, indexed by $1\le u\le\lfloor R^{100}\rfloor$. They are disjoint. Their sum equals one outside (B.14). Consequently
$$
 \begin{split}
 E\left|f_A(Z)\overline{f_B(W)}-\sum_u G_u\right|&\le R^{-3},\\
 E\left|(Q_A f_A)(Z)\overline{(Q_B f_B)(Z)}-\sum_u J_u\right|&\le R^{-3}.
 \end{split}                                                   \tag{B.15}
$$
There is one tail cost on each side, independent of the number of masks. The pair satisfies
$$
 d=2d_A d_B\le R^{60001},\qquad D_u=4du^2\le R^{60202}\le R^{80100}.
$$

### B.7. Close anchors

Suppose both atoms are retained and $\xi=a-a'\in\mathcal A_2(220000)$. Choose $q,a_0$ with
$$
 1\le q\le R^{220000},\qquad \xi=a_0/q+\delta,\qquad
 |\delta|\le R^{220000}/N^2 .
$$
For each retained mask define $G=e(a_0n/q)G_u$, $J=e(a_0n/q)J_u$. These functions have modulus at most one and period $qD_u\le R^{300100}$. Apply (B.7) twice and (B.13) once to obtain
$$
 |EG-EJ|\le2 R^{-210}\le R^{-200}.
$$
Take the tests $Y,Y_P$ in (B.8) with $U=U_A,V=U_B$ and this $\delta$. Using that all means in the following display have modulus at most one gives
$$
 \begin{aligned}
 |E(GY)-E(JY_P)|
 &\le |E(GY)-(EG)(EY)|+|EG-EJ|\,|EY|\\
 &\quad+ |EJ|\,|EY-EY_P|+|E(JY_P)-(EJ)(EY_P)|\\
 &\le4R^{-200}.
 \end{aligned}
$$
Each term uses the full empirical average with its original denominator. Formula (B.6) and the original factorization identify the two tested pairs by summing over masks, with the two errors in (B.15). Therefore the close pair error is at most
$$
 2R^{-3}+4R^{100}R^{-200}\le R^{-1}.                            \tag{B.16}
$$
The radial approximation $a_0/q$ was used only to compare a pair of already fixed images. Each image retains its own full radial frequency.

### B.8. Separated anchors

If at least one atom is discarded, the projected pair vanishes and detection bounds the original pair by $R^{-1}$. Suppose both are retained and $\xi\notin\mathcal A_2(220000)$. The original pair again contributes at most $R^{-1}$ by detection. We prove the bound $2/R$ for the projected pair.

Use (B.15) on the projected residue product and fix a mask, writing $D=D_u$. Fix also one turn from each of the two angular averages before taking the empirical sum. Both real remainders are now evaluated on fixed rotations of the same input $Z$. The two rotated cuts give convex conditions on the lift for each fixed slope. A rotated remainder has both pure and mixed quadratic coefficients bounded by $R^{10500}/N^2$, since rotation replaces $y$ by $s x+c y$ with $s^2+c^2=1$. There is no restriction needed on the linear part in the argument below.

The resulting integrand on the intersection of cuts and the disk has the form
$$
 J_u(\gamma,\lambda)e(A_\gamma h^2+B_\gamma hb+C_\gamma b^2+
                        L_\gamma h+M_\gamma b).
$$
The leading coefficient satisfies
$$
 |A_\gamma-\xi(k^2+j^2)|
 \le24K^2R^{10500}/N^2
 =96R^{10500}/H^2\le R^{11000}/H^2 .                            \tag{B.17}
$$
Indeed on substitution of $Z$ the changes are the differences of the pure coefficients times $k^2,j^2$ and of the mixed coefficient times $-kj$. Each coefficient difference is at most $2R^{10500}/N^2$. The weight is bounded by one and constant once $\gamma,b$ and $h\bmod D$ are fixed.

Set $X=R^{110}$ in this subsection. Suppose the modulus of the normalized sum for this mask and these turns exceeds $X^{-1}$. The argument of B.2 gives at least $|\Gamma|/(2X)\ge K^2/X^5$ slopes with unnormalized sum at least $H^2/(8X)$. In each of them split by $b$ and $h\bmod D$. There are at most $3HD$ groups. One group therefore has an unweighted phase sum of modulus at least
$$
 H/(24DX)\ge (4H/D)/X^3 .
$$
This inference uses the constant weight on the group and its modulus bound. Any nonempty group is a consecutive progression $h=r+D(A+i)$, $0\le i<L$, with $0\le r<D$ and $L\le4H/D$. The full phase after restriction is
$$
 D^2 A_\gamma(A+i)^2+
 D(2A_\gamma r+B_\gamma b+L_\gamma)(A+i)+
 A_\gamma r^2+B_\gamma rb+C_\gamma b^2+L_\gamma r+M_\gamma b .
$$
In particular the translated linear term is present. Since $D\le X^{800}$ and $X^{830}\le H$, (B.4) applies with $T=4H/D$, $V=X^3$. It gives
$$
 1\le q\le X^{10},\qquad
 \|qD^2 A_\gamma\|_{\mathbb T}\le X^9 D^2/H^2 .
$$
A common $q$ works on at least $K^2/X^{15}$ slopes. Use (B.17) and $R^{11000}=X^{100}$ to get, on those slopes,
$$
 \|qD^2\xi(k^2+j^2)\|_{\mathbb T}
 \le (X^9+X^{110})D^2/H^2\le X^{1712}/H^2.
$$
Now apply (B.5) to the pure coefficient with $U=X^{15}$ and $\eta=X^{1712}/H^2$. We have $1000U\le K$ and $K^8\eta\le1$ because $K=R^{10^9}$ and $H=2R^{999\cdot10^9}$. There is a positive multiplier $a_1\le X^{60}$ with
$$
 a_1 qD^2\le X^{1670},\qquad
 \|a_1 qD^2\xi\|_{\mathbb T}\le X^{1832}/(KH)^2 .
$$
Both bounds fit $\mathcal A_2(220000)$ since $X^{2000}=R^{220000}$. This is a contradiction.

The bound $R^{-110}$ is uniform in both turns. Average over them and sum the masks to obtain a projected pair bound of $R^{-3}+R^{100}R^{-110}\le2/R$. Continuity of the finite sums and convexity of the complex norm ball give the same bound for closed convex mixtures. Combining with the original pair bound gives $3/R$. Together with (B.16) and the discarded case this proves (B.1).

### B.9. Real tensors and the Gram comparison

Let $X,Y\ge1$ be arbitrary real budgets. A generator at budget $X$ is zero or the function
$$
 i\longmapsto X\cos(\alpha i^2+\beta i+\chi),\qquad 1\le i\le N ,
$$
extended by zero to all other integers. Use the analogous definition for $Y$. A plane tensor $p$ consists of the pair of functions $p_1=f(x)g(y)$ and $p_2=f(u)g(v)$ on labels, where $Z=(x,y)$, $W=(u,v)$ and $f,g$ are generators at the two budgets.

**Real tensor theorem.** For all sufficiently large $N$ and every $X,Y\ge1$ there is one assignment $p\mapsto M p$ of real functions on labels such that for all plane tensors $p,q$,
$$
 \begin{aligned}
 |E p_1|,\ |E M p|&\le XY,\\
 |E p_1-E M p|&\le 3R^{-1}XY,\\
 |E(p_1 q_2)-E((M p)(M q))|&\le 3R^{-1}(XY)^2 .                 \tag{B.18}
 \end{aligned}
$$
In particular this assignment is made before $p,q$ are chosen. The threshold for $N$ is independent of the budgets.

For complex scalars $s,t$ of modulus at most one the product $\Re(s A)\Re(t B)$ is half the real part of
$$
 s\bar t\,A\overline B+st\,AB.
$$
Use (B.1) for $A,B$ and $A,\bar B$. Conjugation is preserved by the assignment, so the pair error for the two real parts is still at most $3/R$. The constant atom supplies the first moment estimate. Products of two unscaled cosine generators equal the average of the cosines of the sum and the difference of their phases on the square $[1,N]^2$. Each cosine there is a real part $\Re(s A)$, converting radians to turns by division by $2\pi$ and placing the constant phase in $s$. The common square indicator makes this identity valid on every integer pair with exactly the specified zero extension. Zero generators are covered by taking both scalars zero.

Choose one such representation for every tensor, using its same two generating functions at $Z$ and $W$. Define $M p$ by replacing its two unscaled real parts by their images at $Z$, averaging and multiplying by $XY$. Extend by zero on pairs of functions outside the tensor set. Each image is pointwise bounded by $XY$. Averaging the first moment estimates gives the second line of (B.18). Expanding the two averages in a pair gives four estimates, each weighted by $(XY)^2/4$, proving the last line. The choice of a representation need not be unique.

Finally put $v_p=(M p-E M p)/\sqrt{|\Gamma||\Lambda|}$ in the ordinary real Euclidean space indexed by the sample. Then
$$
 \left|E(p_1q_2)-(E p_1)(E q_1)-\langle v_p,v_q\rangle\right|
 \le9R^{-1}(XY)^2 .
$$
Indeed the product of the means changes by at most $6R^{-1}(XY)^2$, and the remaining term uses (B.18). The same bound extends to independent convex combinations in the two tensor slots by averaging the vectors with the same weights. In particular, at $X=N^{10^{-66}}$, $Y=N^{10^{-14}}$, the net saving in this comparison is
$$
 10^{-12}-2(10^{-66}+10^{-14})>100\cdot 10^{-120}.
$$

### Passage to closed convex hulls

In particular take the same convex combination in the two slots of the comparison. The squared norm of the averaged vector is nonnegative. If $a$ and $b$ are finite convex combinations of their respective generators, their product has the product convex weights on these tensors. This gives
$$
              \Lambda(a,b,a,b)\ge T(a,b)^2-9R^{-1}(XY)^2.
$$
Both sides are continuous in the original interval inputs since the sample is finite. Passing to the two closed convex hulls proves the projection estimate. This last limit does not require the model assignment itself to be continuous. The existential constant in ModelGoal can be taken to be 3 in (B.18). Centering accounts for the factor 9 in the projection estimate.

All thresholds used above are uniform over the indicated functions. The proof of the main theorem invokes the inverse estimate at only the two fixed values in Section 3. Taking the maximum of the finitely many thresholds proves the asserted eventual bound. $\square$

## Formal statement and provenance

The main declaration in [Main.lean](Unconditional773/Main.lean) is

```lean
namespace IndependentPowerAudit

theorem unconditional : Target :=
  power_from_cube Cube.cube_goal Recovery.recovery_goal model_verified

end IndependentPowerAudit
```

The base file [IndependentPowerAudit.lean](Erdos773/IndependentPowerAudit.lean) contains the definitions and reduction, the first moments, the signed completion argument and the detection estimates. The proofs of [CubeGoal](Unconditional773/Cube.lean), [RecoveryGoal](Unconditional773/Recovery.lean) and [ModelGoal](Unconditional773/ModelProof.lean) discharge the three arguments. The stronger assertion on roots is the intermediate `RootClaim` used by the reduction. [Solution.lean](Solution.lean) also exposes it as `four_distinct_roots`. The named final theorem is the eventual strict inequality for the finite maximum. [Statement.lean](Unconditional773/Statement.lean) proves its equivalence to the explicit bound for every allowed finite subset. Main.lean also derives the negation of the almost-full statement. The [verification instructions](VERIFICATION.md) describe the build, the comparison with [Challenge.lean](Challenge.lean), the kernel checks and their limits.

Tyler Holland supplied the project history, directed the research question and selected the target, quantifiers, proof obligations and verification requirements. The supplied research materials include earlier AI-assisted arguments, a proposed rotation proof, referee notes and a formal conditional reduction. The surviving record does not assign every earlier idea to an individual. The unconditional proof was developed by OpenAI Codex with separate AI agents working on the bounded cube, global recovery, and common model. AI work included the new arguments, Lean formalization, testing, manuscript preparation and literature comparison. Separate AI agents performed the formal and mathematical adversarial reviews after the theorem compiled. For this edition Codex grouped the Lean sources by topic, prepared the Comparator modules and metadata, updated the cross-references and ran local verification. These are internal checks. No independent human peer review or determination of priority is claimed.

The argument for the paired box estimate is related to [Kravitz, Kuca and Leng, Lemma 6.1](https://arxiv.org/pdf/2407.08636#page=41). The inverse theorem of [Green and Tao](https://arxiv.org/abs/math/0503014) is background. Here the two rotation equations supply the extra constraints used to pass from the cube to a global wave. The [literature review](Literature.md) gives the scope of the search, quantitative comparisons and historical references.
