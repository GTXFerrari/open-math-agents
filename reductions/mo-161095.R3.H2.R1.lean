import OMAReductions.R_mo_161095_R3

-- Reduction mo-161095.R3.H2.R1 of step mo-161095.R3.H2
-- Credit: @GTXFerrari

/-!
# Descent at the two maxima of a pair of Hikorski triples

Griffiths, MathOverflow 161095. Compare the signed-root identities
in the merged reductions mo-161095.R1 and R2. We work with the
shifts of the two middle entries above the minima and normalize
the maxima independently. This gives a generalized Pell equation
with a positive right side dividing the difference of the normalized
shifts. We prove a finite seed bound and a special orbit theorem for
normalized shifts at distance one or two.
-/

namespace OMA.R_mo_161095_R3_H2_R1

/-- Every positive solution of V B² − Y A² = t, 0 < t < V, is in the
forward orbit of a bounded positive seed, for any positive Pell unit. -/
lemma descent {Y V t u w : ℕ} (_hy : 0 < Y) (ht : 0 < t) (tv : t < V)
    (hu : 1 < u) (_hw : 0 < w) (unit : u^2 = 1+Y*V*w^2)
    (A B : ℕ) (ha : 0 < A) (hb : 0 < B) (norm : V*B^2 = Y*A^2 + t) :
    ∃ i j n : ℕ, 0 < i ∧ 0 < j ∧ j < u ∧ i^2 ≤ V*w^2*t ∧
      V*j^2 = Y*i^2+t ∧
      (V ≡ Y [MOD t] → A ≡ B [MOD t] → i ≡ j [MOD t]) ∧
      (A,B) = (fun z : ℕ × ℕ => (u*z.1+V*w*z.2,Y*w*z.1+u*z.2))^[n] (i,j) := by
  induction A using Nat.strong_induction_on generalizing B with
  | h A ih =>
    have hv : 0 < V := by omega
    have c1 : (u*A)^2+V*w^2*t = (V*w*B)^2 + A^2 := by
      linear_combination (A^2)*unit - (V*w^2)*norm
    by_cases bound : A^2 ≤ V*w^2*t
    · refine ⟨A,B,0,ha,hb,?_,bound,norm,fun _ h => h,rfl⟩
      have le : V*B^2 ≤ t*u^2 := by
        rw [norm,unit]
        nlinarith only [Nat.mul_le_mul_left Y bound]
      by_contra! bad
      have := Nat.mul_le_mul_left V (Nat.pow_le_pow_left bad 2)
      have := Nat.mul_lt_mul_of_pos_right tv (show 0 < u^2 by positivity)
      omega
    have h1 : V*w*B < u*A := by
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      omega
    have h2 : Y*w*A < u*B := by
      have e : (u*B)^2 = (Y*w*A)^2+B^2+Y*w^2*t := by
        linear_combination (B^2)*unit + (Y*w^2)*norm
      by_contra! bad
      have := Nat.pow_le_pow_left bad 2
      have : 0 < B^2 := by positivity
      omega
    let x := u*A - V*w*B
    let y := u*B - Y*w*A
    have hx : 0 < x := Nat.sub_pos_of_lt h1
    have hy' : 0 < y := Nat.sub_pos_of_lt h2
    have ex : x+V*w*B = u*A := Nat.sub_add_cancel h1.le
    have ey : y+Y*w*A = u*B := Nat.sub_add_cancel h2.le
    have ra : A = u*x + V*w*y := by
      symm
      linear_combination u*ex + (V*w)*ey + A*unit
    have rb : B = Y*w*x + u*y := by
      symm
      linear_combination (Y*w)*ex + u*ey + B*unit
    have norm' : V*y^2 = Y*x^2 + t := by
      rw [ra,rb] at norm
      linear_combination norm - (V*y^2)*unit + (Y*x^2)*unit
    have lt : x < A := by
      have := Nat.mul_lt_mul_of_pos_right hu hx
      omega
    obtain ⟨i,j,n,hi,hj,ju,li,hn,keep,orb⟩ := ih x lt y hx hy' norm'
    refine ⟨i,j,n+1,hi,hj,ju,li,hn,?_,?_⟩
    · intro vy ab
      apply keep vy
      have e := ab.mul_left u
      rw [← ex,← ey] at e
      exact ((vy.mul_right w).mul ab.symm).add_right_cancel e
    rw [Function.iterate_succ_apply',← orb]
    exact Prod.ext ra rb

lemma least_unit {D : ℕ} (hd : 0 < D) (ns : ¬IsSquare D) :
    ∃ u w : ℕ, 1 < u ∧ 0 < w ∧ u^2 = 1 + D*w^2 ∧
    ∀ a b : ℕ, 1 < a → 0 < b → a^2 = 1 + D*b^2 → u ≤ a := by
  classical
  have ex : ∃ u : ℕ, 1 < u ∧ ∃ w : ℕ, 0 < w ∧ u^2 = 1+D*w^2 := by
    obtain ⟨z,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
      (show (0:ℤ) < D by exact_mod_cast hd) (mt Int.isSquare_natCast_iff.mp ns)
    refine ⟨z.x.toNat,by omega,z.y.toNat,by omega,?_⟩
    have h := eq_add_of_sub_eq z.prop
    zify
    rwa [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  obtain ⟨hu,w,hw,e⟩ := Nat.find_spec ex
  exact ⟨_,w,hu,hw,e,fun a b ha hb h => Nat.find_min' ex ⟨ha,b,hb,h⟩⟩

lemma small_seed {Y V t u i j : ℕ} (hy : 0 < Y) (lt : Y < V)
    (ht : 0 < t) (td : t ≤ V-Y) (small : (V-Y)*(u-1) ≤ 2*Y)
    (hi : 0 < i) (hj : 0 < j) (ju : j < u) (e : V*j^2 = Y*i^2 + t) :
    i = 1 ∧ j = 1 ∧ t = V-Y := by
  have dj := (Nat.mul_le_mul_left (V-Y) (show j ≤ u-1 by omega)).trans small
  have le : i ≤ j := by
    by_contra! h
    have a := Nat.mul_le_mul_left Y (Nat.pow_le_pow_left (show j+1 ≤ i by omega) 2)
    have b := Nat.mul_le_mul_right j dj
    rw [Nat.sub_mul,Nat.sub_mul] at b
    have c := Nat.sub_le_iff_le_add.mp b
    nlinarith only [a,c,ht,hy,e]
  have j1 : j = 1 := by
    by_contra! n
    have lt2 : 1 < j^2 := one_lt_pow₀ (by omega) (by decide)
    have a := Nat.mul_lt_mul_of_pos_left lt2 (show 0 < V-Y by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at a
    have b := Nat.mul_le_mul_left Y (Nat.pow_le_pow_left le 2)
    have c := Nat.mul_le_mul_right (j^2) lt.le
    omega
  have i1 : i = 1 := by omega
  rw [i1,j1] at e
  simp only [one_pow,mul_one] at e
  omega

lemma orbit_odd {u w Y V : ℕ} (h : (u+V*w)%2 = 1) (k : (Y*w+u)%2 = 1)
    (n : ℕ) :
    let z := (fun z : ℕ × ℕ => (u*z.1+V*w*z.2,Y*w*z.1+u*z.2))^[n] (1,1)
    z.1%2 = 1 ∧ z.2%2 = 1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only
    obtain ⟨a,b⟩ := ih
    constructor
    · rw [Nat.add_mod,Nat.mul_mod u,Nat.mul_mod (V*w),a,b]
      simpa using (Nat.add_mod u (V*w) 2).symm.trans h
    · rw [Nat.add_mod,Nat.mul_mod (Y*w),Nat.mul_mod u,a,b]
      simpa using (Nat.add_mod (Y*w) u 2).symm.trans k

/-- For adjacent shifts use (2Y+1,2). For shifts two apart use (Y+1,1).
Both reductions have the sole positive seed (1,1). -/
lemma near_orbit {Y V t A B : ℕ} (hy : 0 < Y) (lt : Y < V)
    (ht : 0 < t) (td : t ≤ V-Y) (near : V ≤ Y+2)
    (ha : 0 < A) (hb : 0 < B) (norm : V*B^2 = Y*A^2 + t) :
    let w := 3-(V-Y)
    let u := Y*w+1
    t = V-Y ∧ A%2 = 1 ∧ B%2 = 1 ∧
      ∃ n : ℕ, (A,B) =
        (fun z : ℕ × ℕ => (u*z.1+V*w*z.2,Y*w*z.1+u*z.2))^[n] (1,1) := by
  intro w u
  have facts : 1 < u ∧ 0 < w ∧ u^2 = 1+Y*V*w^2 ∧ (V-Y)*(u-1) ≤ 2*Y ∧
      (u+V*w)%2 = 1 ∧ (Y*w+u)%2 = 1 := by
    dsimp [u,w]
    rcases (show V = Y+1 ∨ V = Y+2 by omega) with h|h <;> rw [h] <;>
      norm_num <;> repeat' apply And.intro
    all_goals first | omega | ring
  obtain ⟨hu,hw,unit,small,o₁,o₂⟩ := facts
  obtain ⟨i,j,n,hi,hj,ju,_,e,_,orb⟩ :=
    descent hy ht (by omega) hu hw unit A B ha hb norm
  obtain ⟨rfl,rfl,rfl⟩ := small_seed hy lt ht td small hi hj ju e
  have both := orbit_odd o₁ o₂ n
  rw [← orb] at both
  exact ⟨rfl,both.1,both.2,n,orb⟩

lemma split_gcd {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    ∃ g X Y : ℕ, 0 < g ∧ 0 < X ∧ X < Y ∧ X.Coprime Y ∧ x = g*X ∧ y = g*Y := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  let d := x.gcd y
  have e : d*(x/d) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have f : d*(y/d) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨d,x/d,y/d,hg,?_,?_,Nat.coprime_div_gcd_div_gcd hg,e.symm,f.symm⟩
  · exact Nat.pos_of_mul_pos_left (e.symm ▸ hx : 0 < d*(x/d))
  · exact Nat.lt_of_mul_lt_mul_left (show d*(x/d) < d*(y/d) by rw [e,f]; exact lt)

lemma normalize {Y V g G A B : ℕ}
    (_gy : 0 < g) (ga : 0 < G) (lt : Y < V) (ab : B < A) (cop : B.Coprime A)
    (e : (G*A)^2*(g*Y)+G*A = (G*B)^2*(g*V)+G*B) :
    ∃ t : ℕ, 0 < t ∧ t ∣ V-Y ∧ A = B + G*g*t ∧ V*B^2 = Y*A^2+t := by
  have id : G*g*(Y*A^2)+A = G*g*(V*B^2)+B := by
    apply Nat.eq_of_mul_eq_mul_left ga
    linear_combination e
  have vs : Y*A^2 < V*B^2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (G*g) h
    omega
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le vs.le
  have ht : 0 < t := by omega
  have atb : A = B + G*g*t := by rw [et,mul_add] at id; omega
  have ta : t ∣ A-B := by rw [atb,Nat.add_sub_cancel_left]; exact dvd_mul_left _ _
  have ct : t.Coprime B := ((Nat.coprime_sub_self_left ab.le).mpr cop.symm).of_dvd_left ta
  refine ⟨t,ht,(ct.pow_right 2).dvd_of_dvd_mul_right ?_,atb,et⟩
  have congr := (Nat.modEq_iff_dvd' ab.le).mpr ta
  have same : Y*B^2 ≡ V*B^2 [MOD t] := by
    apply ((congr.pow 2).mul_left Y).trans
    rw [et]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  rw [Nat.sub_mul]
  exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ lt.le)).mp same

lemma nonsquare {Y V t A B : ℕ} (hy : 0 < Y) (tv : 0 < t)
    (ab : B < A) (d : t ∣ A-B)
    (eq : V*B^2 = Y*A^2+t) : ¬IsSquare (Y*V) := by
  rintro ⟨k,hk⟩
  have sq : (k*B)^2 = (Y*A)^2+Y*t := by
    linear_combination Y*eq - B^2*hk
  have le : Y*A + 1 ≤ k*B := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show k*B ≤ Y*A by omega) 2
    have : 0 < Y*t := by positivity
    omega
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt ab) d
  have h' := Nat.mul_le_mul_left Y (show t ≤ A by omega)
  nlinarith only [sq,Nat.pow_le_pow_left le 2,h',Nat.zero_le (Y*A)]

lemma seed_order {Y V t i j : ℕ} (hy : 0 < Y) (lt : Y < V)
    (td : t ≤ V-Y) (hj : 0 < j) (norm : V*j^2 = Y*i^2+t) :
    j < i ∨ (i = 1 ∧ j = 1 ∧ t = V-Y) := by
  by_cases le : j < i
  · exact Or.inl le
  right
  have a := Nat.mul_le_mul_left Y (Nat.pow_le_pow_left (not_lt.mp le) 2)
  have b := Nat.mul_le_mul_left (V-Y) (one_le_pow₀ (show 1 ≤ j by omega) (n := 2))
  rw [Nat.sub_mul,Nat.sub_mul] at b
  have c := Nat.mul_le_mul_right (j^2) lt.le
  have t' : t = V-Y := by omega
  have j1 : j = 1 := by
    by_contra h
    have eq := Nat.mul_lt_mul_of_pos_left
      (one_lt_pow₀ (show 1 < j by omega) (by decide : 2 ≠ 0)) (show 0 < V-Y by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at eq
    omega
  rw [j1] at norm
  simp only [one_pow,mul_one] at norm
  have i1 : i = 1 := by
    have e : Y*i^2 = Y*1 := by omega
    have := Nat.eq_of_mul_eq_mul_left hy e
    nlinarith
  exact ⟨i1,j1,t'⟩

/-- A nontrivial seed for the full gap would give a smaller Pell unit.
The extra congruence, preserved by descent, is essential here. -/
lemma principal_seed {Y V t u i j : ℕ} (hy : 0 < Y) (lt : Y < V)
    (full : t = V-Y) (hj : 0 < j) (ju : j < u)
    (norm : V*j^2 = Y*i^2+t) (ij : i ≡ j [MOD t])
    (least : ∀ a b : ℕ, 1 < a → 0 < b → a^2 = 1+Y*V*b^2 → u ≤ a) :
    i = 1 ∧ j = 1 := by
  rcases seed_order hy lt full.le hj norm with h|h
  · have ht : 0 < t := by omega
    obtain ⟨f,hf⟩ := (Nat.modEq_iff_dvd' h.le).mp ij.symm
    have fp : 0 < f := Nat.pos_of_mul_pos_left (by rw [← hf]; omega : 0 < t*f)
    have ie : i = j+t*f := by omega
    have ve : V = Y+t := by omega
    rw [ve,ie] at norm
    have e : j^2 = 1+2*Y*j*f+Y*t*f^2 := by
      apply Nat.eq_of_mul_eq_mul_left ht
      linear_combination norm
    have smaller : Y*f < j := by
      by_contra! bad
      have := Nat.mul_le_mul_left j bad
      nlinarith only [e,this,Nat.zero_le (Y*t*f^2)]
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le smaller.le
    have unit : z^2 = 1+Y*V*f^2 := by
      rw [hz] at e
      rw [ve]
      linear_combination e
    have zbig : 1 < z := by
      have hv := lt_trans hy lt
      have : 0 < Y*V*f^2 := by positivity
      nlinarith
    have := least z f zbig fp unit
    omega
  · exact ⟨h.1,h.2.1⟩

/-- The middle shift is smaller than the minimum. -/
lemma shift_lt {c x y : ℕ} (yx : y ≤ x) (eq : x*y+1 = c^2) : y < c := by
  by_contra! h
  have := Nat.mul_le_mul (h.trans yx) h
  nlinarith

/-- The same product in minimum and maximum coordinates. -/
lemma max_formula {c x y : ℕ} (eq : x*y+1 = c^2) :
    c^2*(x+y+2*c) = ((c+x)^2*y+(c+x))+c := by
  symm
  linear_combination (2*c+x)*eq

/-- As in mo-161095.R2, the product controls the signed trace mod 24.
Here we work directly with the shifted equation. -/
lemma trace_mod {c x y : ℕ} (eq : x*y+1 = c^2) :
    (c+x)^2*y+(c+x) ≡ (c+x)+y [MOD 24] := by
  have lift (d : ℕ) (rule : ∀ a b e : ZMod d, b*e+1 = a^2 →
      (a+b)^2*e+(a+b) = a+b+e) :
      (c+x)^2*y+(c+x) ≡ (c+x)+y [MOD d] := by
    have h := congrArg (fun n : ℕ => (n : ZMod d)) eq
    push_cast at h
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact rule _ _ _ h
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp
    ⟨lift 8 (by decide +kernel),lift 3 (by decide +kernel)⟩

lemma max_order {a p y v : ℕ} (small : 2*y < a) (hp : 0 < p)
    (trace : p+v < a+y) (eq : a^2*y+a = p^2*v+p) : p < a ∧ y < v := by
  have pa : p < a := by
    by_contra! h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have diff : (a+p)*y+1 ≤ p^2 := by
      have aa := Nat.mul_le_mul_right y h
      have bb := Nat.mul_le_mul_left p (show 2*y+1 ≤ p by omega)
      nlinarith only [aa,bb,hp]
    have le := Nat.mul_le_mul_left d diff
    have less := Nat.mul_lt_mul_of_pos_left (show v+d < y by omega)
      (show 0 < p^2 by positivity)
    rw [hd] at eq le less
    nlinarith only [eq,le,less]
  refine ⟨pa,?_⟩
  by_contra! h
  have := Nat.mul_le_mul (Nat.pow_le_pow_left pa.le 2) h
  omega

lemma collision {c r x y u v : ℕ} (hc : 1 < c) (cr : c < r)
    (yx : y ≤ x) (xy : x*y+1 = c^2) (uv : u*v+1 = r^2)
    (eq : c^2*(x+y+2*c)+r = r^2*(u+v+2*r)+c) :
    let a := c+x
    let p := r+u
    p < a ∧ y < v ∧ p+v < a+y ∧
    a^2*y+a = p^2*v+p ∧ a+y ≡ p+v [MOD 24] ∧
    IsSquare (y^2+4*a*y+4) ∧ IsSquare (v^2+4*p*v+4) := by
  intro a p
  have sum : u+v+2*r < x+y+2*c := by
    by_contra! h
    have le := Nat.mul_le_mul_left (c^2) h
    have lt : c^2+(r-c) < r^2 := by
      nlinarith [Nat.sub_add_cancel cr.le]
    have low := Nat.mul_le_mul_left (r-c) (show 1 ≤ u+v+2*r by omega)
    have more := Nat.mul_lt_mul_of_pos_right lt (show 0 < u+v+2*r by omega)
    rw [add_mul] at more
    omega
  have tr : p+v < a+y := by unfold p a; omega
  rw [max_formula xy,max_formula uv] at eq
  have prod : a^2*y+a = p^2*v+p := by unfold a p; omega
  have small : 2*y < a := by have := shift_lt yx xy; unfold a; omega
  obtain ⟨pa,lt⟩ := max_order small (by unfold p; omega) tr prod
  refine ⟨pa,lt,tr,prod,(trace_mod xy).symm.trans ?_,?_,?_⟩
  · change a^2*y+a ≡ p+v [MOD 24]
    rw [prod]
    exact trace_mod uv
  · refine ⟨2*c+y,?_⟩
    unfold a
    linear_combination 4*xy
  · refine ⟨2*r+v,?_⟩
    unfold p
    linear_combination 4*uv

lemma two_dvd_near {Y V t A B G g : ℕ} (hy : 0 < Y) (lt : Y < V)
    (ht : 0 < t) (td : t ≤ V-Y) (near : V ≤ Y+2) (ha : 0 < A) (hb : 0 < B)
    (norm : V*B^2 = Y*A^2+t) (tr : G*A+g*Y ≡ G*B+g*V [MOD 24]) :
    t = V-Y ∧ 2 ∣ g*(V-Y) ∧ A%2 = 1 ∧ B%2 = 1 := by
  obtain ⟨e,oa,ob,_⟩ := near_orbit hy lt ht td near ha hb norm
  have tm : G*A+g*Y ≡ G*B+g*V [MOD 2] := tr.of_dvd (by decide)
  have gm : G*A ≡ G*B [MOD 2] :=
    (show A ≡ B [MOD 2] from oa.trans ob.symm).mul_left G
  have dv := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left g lt.le)).mp (gm.add_left_cancel tm)
  rw [← Nat.mul_sub] at dv
  exact ⟨e,dv,oa,ob⟩

lemma large_scale {Y V t A B G g : ℕ} (lt : Y < V)
    (gg : 0 < G) (td : t ≤ V-Y) (dif : A = B + G*g*t)
    (tr : G*B+g*V < G*A+g*Y) : 1 < G := by
  by_contra! h
  have e : G = 1 := by omega
  rw [e,one_mul] at dif
  rw [e,one_mul,one_mul] at tr
  have d := Nat.mul_le_mul_left g (show Y+t ≤ V by omega)
  rw [mul_add] at d
  omega

lemma first_step {Y V g G u w A B : ℕ} (hy : 0 < Y) (lt : Y < V)
    (gy : 0 < g) (ga : 1 < G) (near : V ≤ Y+2) (par : 2 ∣ g*(V-Y))
    (dif : A = B + G*g*(V-Y))
    (unit : u^2 = 1+Y*V*w^2)
    (least : ∀ a b : ℕ, 1 < a → 0 < b → a^2 = 1+Y*V*b^2 → u ≤ a)
    (one : (A,B) = (u*1+V*w*1,Y*w*1+u*1)) : False := by
  simp only [Prod.mk.injEq,mul_one] at one
  have d : 0 < V-Y := by omega
  have eq : w = G*g := by
    apply Nat.eq_of_mul_eq_mul_right d
    rw [Nat.mul_sub,mul_comm w V,mul_comm w Y]
    omega
  have hv := hy.trans lt
  have bound (a b : ℕ) (ha : 1 < a) (hb : 0 < b) (e : a^2 = 1+Y*V*b^2) : w ≤ b := by
    have h := Nat.pow_le_pow_left (least a b ha hb e) 2
    rw [e,unit] at h
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) (by positivity))
  have low := Nat.mul_le_mul_right g ga
  rcases (show V = Y+1 ∨ V = Y+2 by omega) with h|h
  · have hi := bound (2*Y+1) 2 (by omega) (by decide) (by rw [h]; ring)
    rw [h,Nat.add_sub_cancel_left,mul_one] at par
    omega
  · have hi := bound (Y+1) 1 (by omega) (by decide) (by rw [h]; ring)
    omega

/-- Principal orbit. For fixed normalized shifts and iteration there
are only the divisor pairs of the known difference divided by V−Y to
check. If V−Y ≤ 2 the first iterate is excluded as well. -/
def H1 : Prop :=
  ∀ (Y V u w : ℕ), 0 < Y → Y < V → Y.Coprime V → ¬IsSquare (Y*V) →
    1 < u → 0 < w → u^2 = 1+Y*V*w^2 →
    (∀ a b : ℕ, 1 < a → 0 < b → a^2 = 1+Y*V*b^2 → u ≤ a) →
    ∀ n : ℕ, 0 < n →
    let z := (fun z : ℕ × ℕ => (u*z.1+V*w*z.2,Y*w*z.1+u*z.2))^[n] (1,1)
    let A := z.1
    let B := z.2
    ∀ g G : ℕ, 0 < g → 1 < G → B.Coprime A →
      A = B + G*g*(V-Y) → 2*g*V < G*B →
      (V ≤ Y+2 → 2 ≤ n ∧ 2 ∣ g*(V-Y) ∧ A%2 = 1 ∧ B%2 = 1) →
      G*A+g*Y ≡ G*B+g*V [MOD 24] →
      ¬(IsSquare ((g*Y)^2+4*(G*A)*(g*Y)+4) ∧ IsSquare ((g*V)^2+4*(G*B)*(g*V)+4))

/-- Proper divisor orbits. A finite seed search (j < u, i² ≤ V w² t)
for each normalized pair and divisor t precedes the same recurrence.
Only gaps at least three and seeds strictly off the diagonal remain. -/
def H2 : Prop :=
  ∀ (Y V u w : ℕ), 0 < Y → Y+3 ≤ V → Y.Coprime V → ¬IsSquare (Y*V) →
    1 < u → 0 < w → u^2 = 1+Y*V*w^2 →
    (∀ a b : ℕ, 1 < a → 0 < b → a^2 = 1+Y*V*b^2 → u ≤ a) →
    ∀ t i j : ℕ, 0 < t → t < V-Y → t ∣ V-Y →
      0 < j → j < i → j < u → i^2 ≤ V*w^2*t → t ∣ i-j →
      V*j^2 = Y*i^2+t →
    ∀ n : ℕ,
    let z := (fun z : ℕ × ℕ => (u*z.1+V*w*z.2,Y*w*z.1+u*z.2))^[n] (i,j)
    let A := z.1
    let B := z.2
    ∀ g G : ℕ, 0 < g → 1 < G → B.Coprime A →
      A = B + G*g*t → 2*g*V < G*B → G*B+g*V < G*A+g*Y →
      G*A+g*Y ≡ G*B+g*V [MOD 24] →
      ¬(IsSquare ((g*Y)^2+4*(G*A)*(g*Y)+4) ∧ IsSquare ((g*V)^2+4*(G*B)*(g*V)+4))

lemma orbits (principal : H1) (other : H2)
    {Y V g G A B : ℕ} (gy : 0 < g) (ga : 0 < G) (hy : 0 < Y)
    (lt : Y < V) (cop : Y.Coprime V) (hb : 0 < B) (ab : B < A) (ba : B.Coprime A)
    (small : 2*g*V < G*B) (tr : G*B+g*V < G*A+g*Y)
    (e : (G*A)^2*(g*Y)+G*A = (G*B)^2*(g*V)+G*B)
    (modTr : G*A+g*Y ≡ G*B+g*V [MOD 24])
    (s1 : IsSquare ((g*Y)^2+4*(G*A)*(g*Y)+4))
    (s2 : IsSquare ((g*V)^2+4*(G*B)*(g*V)+4)) : False := by
  obtain ⟨t,ht,dv,dif,norm⟩ := normalize gy ga lt ab ba e
  have td := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have big := large_scale lt ga td dif tr
  have dt : t ∣ A-B := by rw [dif,Nat.add_sub_cancel_left]; exact dvd_mul_left _ _
  have ns := nonsquare hy ht ab dt norm
  have hv := hy.trans lt
  have ha := hb.trans ab
  obtain ⟨u,w,hu,hw,unit,least⟩ := least_unit (Nat.mul_pos hy hv) ns
  obtain ⟨i,j,n,hi,hj,ju,li,hn,keep,orb⟩ :=
    descent hy ht (by omega) hu hw unit A B ha hb norm
  have ij := keep ((Nat.modEq_iff_dvd' lt.le).mpr dv).symm
    ((Nat.modEq_iff_dvd' ab.le).mpr dt).symm
  rcases td.eq_or_lt with full|proper
  · obtain ⟨rfl,rfl⟩ := principal_seed hy lt full hj ju hn ij least
    have np : 0 < n := by
      by_contra! bad
      have : n = 0 := by omega
      rw [this] at orb
      have eq : (A,B) = (1,1) := orb
      simp only [Prod.mk.injEq] at eq
      omega
    have cut : V ≤ Y+2 → 2 ≤ n ∧ 2 ∣ g*(V-Y) ∧ A%2 = 1 ∧ B%2 = 1 := by
      intro near
      obtain ⟨_,par,oa,ob⟩ := two_dvd_near hy lt ht td near ha hb norm modTr
      refine ⟨?_,par,oa,ob⟩
      by_contra! low
      have one : n = 1 := by omega
      rw [one] at orb
      rw [full] at dif
      exact first_step hy lt gy big near par dif unit least orb
    have finish := principal Y V u w hy lt cop ns hu hw unit least n np
    rw [← orb] at finish
    rw [full] at dif
    exact finish g G gy big ba dif small cut modTr ⟨s1,s2⟩
  · have far : Y+3 ≤ V := by
      by_contra! h
      have eq := (two_dvd_near hy lt ht td (by omega) ha hb norm modTr).1
      omega
    have ji := (seed_order hy lt td hj hn).resolve_right fun e => proper.ne e.2.2
    have div := (Nat.modEq_iff_dvd' ji.le).mp ij.symm
    have finish := other Y V u w hy far cop ns hu hw unit least t i j ht proper dv
      hj ji ju li div hn n
    rw [← orb] at finish
    exact finish g G gy big ba dif small tr modTr ⟨s1,s2⟩

theorem main : H1 → H2 → OMA.R_mo_161095_R3.H2 := by
  intro principal other c r x y u v hc cr hy yx hv vu xy uv eq
  obtain ⟨pa,lt,tr,prod,modTr,s1,s2⟩ := collision hc cr yx xy uv eq
  obtain ⟨g,Y,V,gy,lo,ord,cop,ey,ev⟩ := split_gcd hy lt
  obtain ⟨G,B,A,ga,hb,ab,ba,ep,ea⟩ :=
    split_gcd (show 0 < r+u by omega) pa
  have small : 2*v < r+u := by have := shift_lt vu uv; omega
  rw [ey,ev,ea,ep] at tr prod modTr
  rw [ey,ea] at s1
  rw [ev,ep] at s2 small
  rw [← mul_assoc] at small
  exact orbits principal other gy ga lo ord cop hb ab ba small tr prod modTr s1 s2

end OMA.R_mo_161095_R3_H2_R1
