import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1

-- Credit: @GTXFerrari
namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1_H3_R1

/-!
# Balancing coprime factors and reducing the norm

When n = t², split the prime powers of x between the coprime parts of
z − t and z + t. Even in the presence of common divisors, the two factors
of the base must be very close in relative size. A power comparison gives
a lower bound on x depending on the gcd of the two factors of x^n.

For nonsquare n = 8m+1, cancel the gcd of z and x^m. Legendre's criterion
then forces at least m+1 reduced upper convergents with a common numerator,
for square roots of successive odd powers of x. The residual norm is the
residue of the squared numerator modulo a squared denominator.
-/

/-- Split whole prime powers of the base by which of the two coprime
targets they can meet. The factor c is allowed on either side. -/
theorem splitBase {x n c u v : ℕ} (hx : 0 < x) (h : u.Coprime v)
    (dvd : x ^ n ∣ c * (u * v)) :
    ∃ a b : ℕ, x = a * b ∧ a.Coprime b ∧ a ^ n ∣ c * u ∧ b ^ n ∣ c * v := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hu : p ∣ u
    · have hv := hp.coprime_iff_not_dvd.mpr
        (show ¬ p ∣ v from fun hv => hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hu hv))
      refine ⟨p ^ k,1,by simp,by simp,?_,by simp⟩
      apply ((hv.pow_left k).pow_left n).dvd_of_dvd_mul_right
      rwa [mul_assoc]
    · have hc := hp.coprime_iff_not_dvd.mpr hu
      refine ⟨1,p ^ k,by simp,by simp,by simp,?_⟩
      apply ((hc.pow_left k).pow_left n).dvd_of_dvd_mul_right
      rwa [mul_assoc,mul_comm v u]
  | coprime a b ha hb hab ia ib =>
    rw [mul_pow] at dvd
    obtain ⟨r,s,ra,rs,hr,hs⟩ := ia (by omega) (dvd_trans (dvd_mul_right _ _) dvd)
    obtain ⟨t,w,tb,tw,ht,hw⟩ := ib (by omega) (dvd_trans (dvd_mul_left _ _) dvd)
    subst a b
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hab
    refine ⟨r*t,s*w,by ring,?_,?_,?_⟩
    · rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      exact ⟨⟨rs,hab.1.2⟩,hab.2.1.symm,tw⟩
    · rw [mul_pow]
      exact (hab.1.1.pow n n).mul_dvd_of_dvd_of_dvd hr ht
    · rw [mul_pow]
      exact (hab.2.2.pow n n).mul_dvd_of_dvd_of_dvd hs hw

private theorem largePow {n : ℕ} (hn : 9 ≤ n) : 8 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem binomialStep (b n : ℕ) : (b + n) * b ^ n ≤ b * (b+1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (b+1) ih, Nat.zero_le (k*b^k)]

/-- If a^n / b^n < 2^m with a > b, Bernoulli's inequality gives n < mb. -/
theorem balancedExponent {a b n m : ℕ} (hb : 0 < b) (ba : b < a)
    (less : a ^ n < 2 ^ m * b ^ n) : n < m*b := by
  have step : 2 * b ^ b ≤ a ^ b := by
    apply le_of_mul_le_mul_left _ hb
    calc
      _ = (b + b) * b ^ b := by ring
      _ ≤ b * (b + 1) ^ b := binomialStep b b
      _ ≤ _ := Nat.mul_le_mul_left b (Nat.pow_le_pow_left ba b)
  by_contra! large
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [pow_add,pow_add, mul_comm m b,pow_mul,pow_mul,← mul_assoc,← mul_pow] at less
  exact less.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_left step m) (Nat.pow_le_pow_left ba.le k))

private theorem factorBalance {a b n g t z : ℕ} (hn : 9 ≤ n) (hb : 0 < b) (ba : b < a)
    (ht : t ^ 2 = n) (hg : 0 < g) (gd : g ∣ 2*t) (hz : 3*t < z)
    (prod : (z+t)*(z-t) = (a*b)^n)
    (le : a^n ≤ g*(z+t)) :
    1 < b ∧ a < 2*b ∧ a^n < 2*g^2*b^n := by
  have ha : 0 < a := by omega
  have tt : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega] at ht
    norm_num at ht
    omega
  have gp := Nat.le_of_dvd (by omega : 0 < 2*t) gd
  have gl : 2*g^2 ≤ 8*n := by nlinarith [Nat.pow_le_pow_left gp 2]
  have ratio : a^n < 2*g^2*b^n := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ a^n by omega)
    calc
      a^n*a^n ≤ (g*(z+t))*(g*(z+t)) := Nat.mul_le_mul le le
      _ = (g^2*(z+t))*(z+t) := by ring
      _ < (g^2*(z+t))*(2*(z-t)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 2*g^2*((z+t)*(z-t)) := by ring
      _ = _ := by rw [prod,mul_pow]; ring
  have twice : a < 2*b := by
    by_contra! h
    have l := Nat.pow_le_pow_left h n
    rw [mul_pow] at l
    exact ratio.not_ge ((Nat.mul_le_mul_right _ (gl.trans (largePow hn).le)).trans l)
  exact ⟨by omega,twice,ratio⟩

private theorem powerGap {a b n : ℕ} (hn : 9 ≤ n) (hb : 1 < b) (ba : b < a) :
    b^n + 4*n < a^n := by
  have key : 4*b < b^n := by
    have le := Nat.pow_le_pow_left hb 3
    have l : 8 ≤ b ^ 3 := le
    have f := Nat.mul_lt_mul_of_pos_right (show 4 < b^3 by omega) (show 0 < b by omega)
    rw [← pow_succ] at f
    exact f.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have j := (binomialStep b n).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left ba n))
  exact lt_of_mul_lt_mul_left (by
    nlinarith only [j,Nat.mul_lt_mul_of_pos_right key (show 0 < n by omega)]) (Nat.zero_le b)

/-- Keeping one power in reserve controls the additive error in the
two-term equation. This saves one doubling in the estimate. -/
theorem closePowers {a b n g : ℕ} (hn : 9 ≤ n) (hb : 1 < b) (ba : b < a)
    (near : a^n ≤ g^2*b^n + 4*n) (m : ℕ) (hm : g^2 ≤ 2^m) : n ≤ m*b := by
  by_contra! h
  have pow : 2^m * b^(n-1) ≤ a^(n-1) := by
    by_contra! low
    have := balancedExponent (by omega : 0 < b) ba low
    omega
  have large : 4*n < a^(n-1) := by
    have hi := largePow hn
    rw [show (2 : ℕ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at hi
    exact (show 4*n < 2^(n-1) by omega).trans_le (Nat.pow_le_pow_left (by omega) _)
  have l := Nat.mul_le_mul_right b ((Nat.mul_le_mul_right _ hm).trans pow)
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)] at l
  have r := Nat.mul_le_mul_left (a^(n-1)) ba
  rw [Nat.mul_succ,← pow_succ,Nat.sub_add_cancel (by omega)] at r
  omega

private theorem baseSize {a b m n : ℕ} (hn : 9 ≤ n) (ba : b < a)
    (le : n ≤ m*b) : n^2 < m^2*(a*b) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at le; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at le; omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left le 2)
  rw [mul_pow,sq b]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right ba hb) (by positivity)

/-- The square of g can also be split between a and b, without taking
roots of an approximate equality. The product then forces both divisibilities
to be equalities. -/
private theorem splitScale {a b u v g n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (cop : a.Coprime b) (prod : (a*b)^n = g^2*(u*v))
    (da : a^n ∣ g^2*u) (db : b^n ∣ g^2*v) :
    ∃ r s, g = r*s ∧ r.Coprime s ∧ a^n = r^2*u ∧ b^n = s^2*v := by
  have dg : g^2 ∣ 1*(a^n*b^n) := by rw [one_mul,← mul_pow,prod]; exact dvd_mul_right _ _
  obtain ⟨r,s,eq,rs,dr,ds⟩ := splitBase hg (cop.pow n n) dg
  rw [one_mul] at dr ds
  have ca : (a^n).Coprime (s^2) := Nat.Coprime.of_dvd_right ds (cop.pow n n)
  have cb : (b^n).Coprime (r^2) := Nat.Coprime.of_dvd_right dr (cop.symm.pow n n)
  subst g
  rw [mul_pow,mul_assoc,mul_comm (s^2) u,← mul_assoc] at da
  rw [mul_pow,mul_assoc] at db
  obtain ⟨i,hi⟩ := ca.dvd_of_dvd_mul_right da
  obtain ⟨j,hj⟩ := cb.dvd_of_dvd_mul_left db
  have ij : i*j = 1 := by
    apply mul_left_cancel₀ (show (a*b)^n ≠ 0 by positivity)
    calc
      _ = (a^n*i)*(b^n*j) := by rw [mul_pow]; ring
      _ = (r*s)^2*(u*v) := by rw [← hi,← hj]; ring
      _ = _ := by rw [← prod,mul_one]
  have hi1 := Nat.eq_one_of_dvd_one (show i ∣ 1 from ⟨j,ij.symm⟩)
  have hj1 := Nat.eq_one_of_dvd_one (show j ∣ 1 from ⟨i,by rw [mul_comm,ij]⟩)
  exact ⟨r,s,rfl,rs,by rw [hi,hi1,mul_one],by rw [hj,hj1,mul_one]⟩

private theorem squareOrdered {a b n g t z u v : ℕ} (hn : 9 ≤ n) (ht : t^2 = n)
    (hz : 3*t < z) (hg : 0 < g) (gd : g ∣ 2*t)
    (hb : 0 < b) (ba : b < a) (cop : a.Coprime b)
    (prod : (a*b)^n = g^2*(u*v)) (da : a^n ∣ g^2*u) (db : b^n ∣ g^2*v)
    (orient : (u*g = z+t ∧ v*g = z-t) ∨ (u*g = z-t ∧ v*g = z+t)) :
    1 < b ∧ a < 2*b ∧ a^n < 2*g^2*b^n ∧
      (∀ m : ℕ, g^2 ≤ 2^m → n ≤ m*b) ∧ n^2 < (Nat.log 2 (4*n) + 1)^2 * (a*b) ∧
      ∃ r s : ℕ, g = r*s ∧ r.Coprime s ∧ 0 < s ∧ s < r ∧ r^2 ∣ a^n ∧ s^2 ∣ b^n ∧
        (s^2*a^n = r^2*b^n + 2*g*t ∨ r^2*b^n = s^2*a^n + 2*g*t) := by
  have ha : 0 < a := by omega
  have orig : (z+t)*(z-t) = (a*b)^n := by
    rw [prod]
    rcases orient with ⟨h,j⟩ | ⟨h,j⟩ <;> rw [← h,← j] <;> ring
  have gu : g^2*u ≤ g*(z+t) := by
    rw [show g^2*u = g*(u*g) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at orient
    omega
  have le := (Nat.le_of_dvd (by positivity : 0 < g^2*u) da).trans gu
  obtain ⟨b1,twice,ratio⟩ := factorBalance hn hb ba ht hg gd hz orig le
  obtain ⟨r,s,gr,rs,ar,bs⟩ := splitScale ha hb hg cop prod da db
  have eq : s^2*a^n = r^2*b^n + 2*g*t ∨ r^2*b^n = s^2*a^n + 2*g*t := by
    have e1 : s^2*a^n = g*(u*g) := by rw [ar,gr]; ring
    have e2 : r^2*b^n = g*(v*g) := by rw [bs,gr]; ring
    rw [e1,e2]
    rcases orient with ⟨h,j⟩ | ⟨h,j⟩
    · left
      rw [h,j,show z+t = z-t+2*t by omega]
      ring
    · right
      rw [h,j,show z+t = z-t+2*t by omega]
      ring
  have sp : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [gr,h] at hg)
  have sr : s < r := by
    by_contra! le'
    have tt : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h] at ht; norm_num at ht; omega)
    have lim : 2*g*t ≤ 4*n := by
      nlinarith only [ht,Nat.mul_le_mul_right t (Nat.le_of_dvd (by omega : 0 < 2*t) gd)]
    have gap := powerGap hn b1 ba
    have small : r^2*b^n ≤ s^2*b^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le' 2)
    have big := Nat.mul_lt_mul_of_pos_left gap (show 0 < s^2 by positivity)
    have lo := Nat.le_mul_of_pos_left (4*n) (show 0 < s^2 by positivity)
    rw [mul_add] at big
    omega
  have tt : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h] at ht; norm_num at ht; omega)
  have gl := Nat.le_of_dvd (by omega : 0 < 2*t) gd
  have lim : 2*g*t ≤ 4*n := by nlinarith only [ht,Nat.mul_le_mul_right t gl]
  have rsle : r ≤ g := gr.symm ▸ Nat.le_mul_of_pos_right r sp
  have near : a^n ≤ g^2*b^n + 4*n := by
    have f := Nat.le_mul_of_pos_left (a^n) (show 0 < s^2 by positivity)
    have l := Nat.mul_le_mul_right (b^n) (Nat.pow_le_pow_left rsle 2)
    omega
  have bound := closePowers hn b1 ba near
  have gg : g^2 ≤ 4*n := by nlinarith [Nat.pow_le_pow_left gl 2]
  have lb := baseSize hn ba (bound _ (gg.trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*n)).le))
  exact ⟨b1,twice,ratio,bound,lb,r,s,gr,rs,sp,sr,⟨u,ar⟩,⟨v,bs⟩,eq⟩

/-- No coprimality assumption between x and t is necessary. If they are
coprime, g divides two, and the size bound specializes to n² < 4x. -/
theorem squareRestriction {x z n t : ℕ} (hx : 1 < x) (hn : 9 ≤ n)
    (ht : t^2 = n) (sol : x^n + n = z^2) :
    ∃ a b g : ℕ, x = a*b ∧ a.Coprime b ∧ g ∣ 2*t ∧ g^2 ∣ x^n ∧
      1 < b ∧ a < 2*b ∧ b < a ∧ a^n < 2*g^2*b^n ∧
      (∀ m : ℕ, g^2 ≤ 2^m → n ≤ m*b) ∧ n^2 < (Nat.log 2 (4*n) + 1)^2 * x ∧
      (x.Coprime t → n^2 < 4*x) ∧
      ∃ r s : ℕ, g = r*s ∧ r.Coprime s ∧ 0 < s ∧ s < r ∧ r^2 ∣ a^n ∧ s^2 ∣ b^n ∧
        (s^2*a^n = r^2*b^n + 2*g*t ∨ r^2*b^n = s^2*a^n + 2*g*t) := by
  have hz : 3*t < z := by
    have h := (largePow hn).trans_le (Nat.pow_le_pow_left hx n)
    by_contra! le
    nlinarith only [h,sol,ht,Nat.pow_le_pow_left le 2]
  let g := (z+t).gcd (z-t)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gd : g ∣ 2*t := by
    rw [show 2*t = (z+t)-(z-t) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨u,v,uv,hu,hv⟩ := Nat.exists_coprime (z+t) (z-t)
  have prod : x^n = g^2*(u*v) := by
    calc
      _ = z^2-t^2 := by omega
      _ = (z+t)*(z-t) := Nat.sq_sub_sq z t
      _ = (u*g)*(v*g) := congrArg₂ (· * ·) hu hv
      _ = _ := by ring
  have dg : g^2 ∣ x^n := ⟨u*v,prod⟩
  obtain ⟨a,b,eq,ab,da,db⟩ := splitBase (by omega : 0 < x) uv prod.dvd
  have pa : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at eq; omega)
  have pb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  have extra (A B : ℕ) (e : x = A*B) (lt : B < A)
      (bound : ∀ m : ℕ, g^2 ≤ 2^m → n ≤ m*B)
      (ct : x.Coprime t) : n^2 < 4*x := by
    have d : g ∣ x^n := dvd_trans (by rw [sq]; exact dvd_mul_right _ _) dg
    have gp := (Nat.Coprime.of_dvd_left d (ct.pow_left n)).dvd_of_dvd_mul_right gd
    have gl := Nat.le_of_dvd (by decide : 0 < 2) gp
    rw [e]
    exact baseSize hn lt (bound 2 (Nat.pow_le_pow_left gl 2))
  rcases lt_trichotomy b a with ba | rfl | ba
  · obtain ⟨b1,tw,rat,bd,lb,th⟩ := squareOrdered hn ht hz hg gd pb ba ab
      (eq ▸ prod) da db (.inl ⟨hu.symm,hv.symm⟩)
    exact ⟨a,b,g,eq,ab,gd,dg,b1,tw,ba,rat,bd,eq.symm ▸ lb,extra a b eq ba bd,th⟩
  · have h := (Nat.coprime_self _).mp ab
    simp [h] at eq
    omega
  · rw [mul_comm] at eq
    obtain ⟨a1,tw,rat,bd,lb,th⟩ := squareOrdered hn ht hz hg gd pa ba ab.symm
      (by rw [← eq,prod,mul_comm u v]) db da (.inr ⟨hv.symm,hu.symm⟩)
    exact ⟨b,a,g,eq,ab.symm,gd,dg,a1,tw,ba,rat,bd,eq.symm ▸ lb,extra b a eq ba bd,th⟩

/-- A primitive positive norm no larger than the square root of the
radicand produces an upper convergent, including the equality endpoint. -/
theorem normConvergent {p q D k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (cop : p.Coprime q) (norm : p^2 = D*q^2 + k) (small : k^2 ≤ D) :
    Real.sqrt D < (p : ℝ)/q ∧ ∃ i : ℕ, (p : ℚ)/q = (Real.sqrt D).convergent i := by
  have den : ((p : ℚ)/q).den = q := by
    have h := Rat.den_div_eq_of_coprime (a := p) (b := q) (by exact_mod_cast hq)
      (by simpa using cop)
    simpa only [Int.cast_natCast,Int.natCast_inj] using h
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have posk : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (p : ℝ)^2 = D*(q : ℝ)^2 + k := by exact_mod_cast norm
  have sq : ((p : ℝ)/q)^2 = D + (k : ℝ)/q^2 := by
    rw [div_pow,he,add_div,mul_div_cancel_right₀ _ (by positivity)]
  have lt : Real.sqrt D < (p : ℝ)/q := by
    rw [Real.sqrt_lt (by positivity) (by positivity),sq]
    exact lt_add_of_pos_right _ (by positivity)
  refine ⟨lt,Real.exists_rat_eq_convergent ?_⟩
  rw [den,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,abs_sub_comm,abs_of_pos (sub_pos.mpr lt)]
  have low : (k : ℝ) ≤ Real.sqrt D :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast small)
  have diff : ((p : ℝ)/q - Real.sqrt D) * ((p : ℝ)/q + Real.sqrt D) = (k : ℝ)/q^2 := by
    rw [mul_comm,← sq_sub_sq,sq,Real.sq_sqrt (by positivity)]
    ring
  have est := mul_lt_mul_of_pos_left
    (show 2*(k : ℝ) < (p : ℝ)/q + Real.sqrt D by linarith) (sub_pos.mpr lt)
  rw [diff,lt_div_iff₀ (by positivity)] at est
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ posk.le
  calc
    _ = ((p : ℝ)/q - Real.sqrt D)*(2*k)*q^2 := by ring
    _ < _ := by simpa using est

private theorem numberSize {m : ℕ} (hm : 2 ≤ m) :
    (8*m+1)^2 ≤ 2^(4*m+1) ∧ 8*m+1 < (2*2^m)^2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show 4*(k+1)+1 = (4*k+1)+4 by omega,pow_add,pow_succ 2 k]
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2]

private theorem sizeCore {g k m : ℕ} (hm : 2 ≤ m) (eq : g^2*k = 8*m+1)
    (ns : ¬ IsSquare (8*m+1)) : 17 ≤ k ∧ g < 2^m := by
  have hmod : g^2*k % 8 = 1 := by rw [eq]; omega
  have step : ∀ i j : Fin 8, (i.val^2*j.val) % 8 = 1 → j.val = 1 := by decide
  have rem : k % 8 = 1 := by
    apply step ⟨g%8,by omega⟩ ⟨k%8,by omega⟩
    simpa only [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using hmod
  have lb : 17 ≤ k := by
    by_contra! h
    apply ns
    rw [← eq]
    rcases (show k = 1 ∨ k = 9 by omega) with rfl|rfl
    · exact ⟨g,by ring⟩
    · exact ⟨3*g,by ring⟩
  refine ⟨lb,?_⟩
  by_contra! h
  have cmp := Nat.mul_le_mul (Nat.pow_le_pow_left h 2) lb
  nlinarith only [eq,cmp,(numberSize hm).2,sq_nonneg (2^m : ℕ)]

/-- Removing the common divisor keeps every prime of x in the denominator. -/
theorem cancelNorm {x m z : ℕ} (hx : 1 < x) (hm : 2 ≤ m)
    (ns : ¬ IsSquare (8*m+1)) (sol : x^(8*m+1) + (8*m+1) = z^2) :
    ∃ g k p q : ℕ, 0 < g ∧ g^2*k = 8*m+1 ∧ 17 ≤ k ∧ 1 < q ∧
      q*g = x^m ∧ p.Coprime q ∧ p.Coprime x ∧
      p^2 = x^(6*m+1)*q^2 + k := by
  let g := z.gcd (x^m)
  have xp : 0 < x := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
  obtain ⟨p,q,cop,hp,hq⟩ := Nat.exists_coprime z (x^m)
  change z = p*g at hp
  change x^m = q*g at hq
  have e : g^2 * (x^(6*m+1)*q^2) + (8*m+1) = g^2*p^2 := by
    have split : x^(8*m+1) = g^2 * (x^(6*m+1)*q^2) := by
      rw [show 8*m+1 = 6*m+1+m*2 by omega,pow_add,pow_mul,hq]
      ring
    rw [← split,sol,hp]
    ring
  have d : g^2 ∣ 8*m+1 :=
    (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr (e ▸ dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := d
  obtain ⟨big,lt⟩ := sizeCore hm hk.symm ns
  have norm : p^2 = x^(6*m+1)*q^2 + k := by
    apply mul_left_cancel₀ (show g^2 ≠ 0 by positivity)
    rw [mul_add,← hk,e]
  have q1 : 1 < q := by
    by_contra! h
    have a := Nat.mul_le_mul_right g h
    have b : 2^m ≤ x^m := Nat.pow_le_pow_left hx m
    omega
  have cx : p.Coprime x := by
    apply Nat.coprime_of_dvd
    intro r hr rp rx
    have nq : ¬ r ∣ q := fun rq =>
      hr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rp rq)
    have dvd : r^m ∣ q*g := hq ▸ pow_dvd_pow_of_dvd rx m
    have bound := Nat.le_of_dvd hg
      (((hr.coprime_iff_not_dvd.mpr nq).pow_left m).dvd_of_dvd_mul_left dvd)
    exact lt.not_ge ((Nat.pow_le_pow_left hr.two_le m).trans bound)
  exact ⟨g,k,p,q,hg,hk.symm,big,q1,hq.symm,cop,cx,norm⟩

/-- A simultaneous family of upper convergents with a common numerator.
The first m+1 always occur. For a large base the family extends as far
as the continued fraction of the square root of the base itself. -/
theorem simultaneous {x m p q k : ℕ} (hx : 1 < x) (hm : 2 ≤ m)
    (hq : 1 < q) (hk : 0 < k) (le : k ≤ 8*m+1)
    (cop : p.Coprime q) (cx : p.Coprime x) (norm : p^2 = x^(6*m+1)*q^2 + k) :
    p^2 % (q*x^m)^2 = k ∧
    ∀ j : ℕ, j ≤ 3*m → (j ≤ m ∨ k^2 ≤ x^(6*m+1-2*j)) →
      Real.sqrt (↑(x^(6*m+1-2*j) : ℕ)) < (p : ℝ)/↑(q*x^j : ℕ) ∧
      ∃ i : ℕ, (p : ℚ)/↑(q*x^j : ℕ) = (Real.sqrt (↑(x^(6*m+1-2*j) : ℕ))).convergent i := by
  have step (j : ℕ) (hj : j ≤ 3*m) : p^2 = x^(6*m+1-2*j)*(q*x^j)^2 + k := by
    rw [norm,mul_pow,← pow_mul, mul_comm j 2,mul_comm (q^2),← mul_assoc,← pow_add,
      Nat.sub_add_cancel (by omega)]
  constructor
  · have small := le.trans_lt ((numberSize hm).2.trans_le
      (Nat.pow_le_pow_left (Nat.mul_le_mul hq (Nat.pow_le_pow_left hx m)) 2))
    rw [step m (by omega),mul_comm (x^(6*m+1-2*m)),Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt small]
  · intro j hj h
    have xp : 0 < x := by omega
    have qp : 0 < q := by omega
    apply normConvergent (by positivity) hk (Nat.coprime_mul_iff_right.mpr ⟨cop,cx.pow_right j⟩)
      (step j hj)
    rcases h with h|h
    · exact (Nat.pow_le_pow_left le 2).trans ((numberSize hm).1.trans
        ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
    · exact h

/-- Square n, minimal common factor. The larger base factor is even and
the two powers have relative coefficient four. -/
def H1 : Prop :=
  ∀ a b n t : ℕ, 9 ≤ n → n % 8 = 1 → t^2 = n →
    a.Coprime b → 1 < b → b < a → a < 2*b → 2 ∣ a → ¬ 2 ∣ b →
    n < 2*b → n^2 < 4*(a*b) →
    (a*b+n) % 3 ≠ 2 → (a*b+n) % 5 ≠ 2 → (a*b+n) % 5 ≠ 3 →
    ¬ (a^n = 4*b^n + 4*t ∨ 4*b^n = a^n + 4*t)

/-- Square n with nontrivial weights. Their product divides 2t, their
squares divide the respective powers, and the base factors must balance. -/
def H2 : Prop :=
  ∀ a b n t g r s : ℕ, 9 ≤ n → n % 8 = 1 → t^2 = n →
    a.Coprime b → 1 < b → b < a → a < 2*b → Even (a*b) →
    2 < g → g ∣ 2*t → g = r*s → r.Coprime s → 0 < s → s < r →
    r^2 ∣ a^n → s^2 ∣ b^n → a^n < 2*g^2*b^n →
    (∀ m : ℕ, g^2 ≤ 2^m → n ≤ m*b) → n^2 < (Nat.log 2 (4*n) + 1)^2*(a*b) →
    (a*b+n) % 3 ≠ 2 → (a*b+n) % 5 ≠ 2 → (a*b+n) % 5 ≠ 3 →
    ¬ (s^2*a^n = r^2*b^n + 2*g*t ∨ r^2*b^n = s^2*a^n + 2*g*t)

/-- For nonsquare n = 8m+1, exclude a residue of the common numerator
of a family of reduced upper convergents with prescribed denominators. -/
def H3 : Prop :=
  ∀ x m g k p q : ℕ, 1 < x → Even x → 2 ≤ m → ¬ IsSquare (8*m+1) →
    (x+(8*m+1)) % 3 ≠ 2 → (x+(8*m+1)) % 5 ≠ 2 → (x+(8*m+1)) % 5 ≠ 3 →
    0 < g → g^2*k = 8*m+1 → 17 ≤ k → 1 < q → q*g = x^m →
    p.Coprime q → p.Coprime x →
    (∀ j : ℕ, j ≤ 3*m → (j ≤ m ∨ k^2 ≤ x^(6*m+1-2*j)) →
      Real.sqrt (↑(x^(6*m+1-2*j) : ℕ)) < (p : ℝ)/↑(q*x^j : ℕ) ∧
      ∃ i : ℕ, (p : ℚ)/↑(q*x^j : ℕ) = (Real.sqrt (↑(x^(6*m+1-2*j) : ℕ))).convergent i) →
    p^2 % (q*x^m)^2 ≠ k

theorem main : H1 → H2 → H3 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1.H3 := by
  intro plain weighted cf x z n hx _ hn _ ev h8 h3 h5 h5' sol
  have hn9 : 9 ≤ n := by omega
  by_cases ns : IsSquare n
  · obtain ⟨t,ht⟩ := ns
    have te : t^2 = n := by rw [sq,← ht]
    obtain ⟨a,b,g,xe,ab,gd,_,hb,tw,ba,rat,bd,lb,_,r,s,gr,rs,hs,sr,dr,ds,eq⟩ :=
      squareRestriction hx hn9 te sol
    subst x
    by_cases small : g ≤ 2
    · have rg : r ≤ g := gr.symm ▸ Nat.le_mul_of_pos_right r hs
      have r2 : r = 2 := by omega
      have s1 : s = 1 := by omega
      have g2 : g = 2 := by omega
      have even : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow
        (dvd_trans (show 2 ∣ r^2 by rw [r2]; decide) dr)
      have odd : ¬ 2 ∣ b := fun h => Nat.prime_two.not_dvd_one
        (ab.gcd_eq_one ▸ Nat.dvd_gcd even h)
      have bound := bd 2 (Nat.pow_le_pow_left small 2)
      have lt : n < 2*b := by omega
      apply plain a b n t hn9 h8 te ab hb ba tw even odd lt (baseSize hn9 ba bound) h3 h5 h5'
      norm_num [r2,s1,g2] at eq
      exact eq
    · exact weighted a b n t g r s hn9 h8 te ab hb ba tw ev (by omega) gd gr rs hs sr
        dr ds rat bd lb h3 h5 h5' eq
  · obtain ⟨m,rfl⟩ : ∃ m, n = 8*m+1 := ⟨n/8,by omega⟩
    have hm : 2 ≤ m := by
      by_contra! h
      have e : m = 1 := by omega
      subst m
      exact ns ⟨3,rfl⟩
    obtain ⟨g,k,p,q,hg,e,big,hq,qg,cop,cx,norm⟩ := cancelNorm hx hm ns sol
    have le : k ≤ 8*m+1 := e ▸ Nat.le_mul_of_pos_left k (by positivity : 0 < g^2)
    obtain ⟨res,fam⟩ := simultaneous hx hm hq (by omega) le cop cx norm
    exact cf x m g k p q hx ev hm ns h3 h5 h5' hg e big hq qg cop cx fam res

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1_H3_R1
