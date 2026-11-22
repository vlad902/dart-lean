module

public import DartLean.Slop.FPF.FPFSameSideOre
public import DartLean.Slop.FPF.SemiperfectSemiprimeFPF
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingProperties.P_85.Meta
public import DartLean.Slop.RingTheorems.T_378
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentsNotNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime exchange left FPF rings are left Bezout and left semihereditary

Left-handed throughout (`P_79.left`, left ideals, `Q = Qˡ_max(B)`).

**Theorem** (`FPFExchBez.isBezout`, `FPFExchBez.P_71_left`).  A semiprime exchange left FPF ring
`B` is left Bezout and left semihereditary.

The proof runs on the Pierce stalks `S = Q / I_𝔪` of `Q` (`FPFSemiprimeOre.stalkπ`), with `A ⊆ S`
the image of `B`.

1. **The stalk algebra** (`stalk_props`, abstract).  Let `ι : A → S` be injective, `S` Dedekind
   finite, `A` semipotent and orthogonally finite, and assume the *q-form*
   (`QF`): every nonzero left ideal `A a + A b` has `∑ (cₖ a + c'ₖ b) pₖ = 1` with `pₖ ∈ S` and
   `a pₖ, b pₖ ∈ A`.  Then `1 = ∑ εᵢ` with local idempotents, and for a local `e`:
   * any two local idempotents are isomorphic (`exists_iso`: multiply the q-form of `A f` by `e`,
     one term of the sum in the local ring `eAe` is a unit);
   * `V = eAe` is a domain and a left chain ring (`corner_domain`, `corner_chain`; the chain step
     uses Dedekind finiteness of the corner `eSe`);
   * `A ≅ Mₘ(V)` (`matrixEquiv`), so `A` is left Bezout (Warfield, `IsBezout.matrix`), left
     semihereditary (`MP_2_P_71`) and of finite left uniform dimension (`MP_2_P_85`).
2. **The q-form on the stalk** (`qf_stalk`): from left FPF, a faithful f.g. left ideal
   `N = A' + B(1 - g)` is a generator, and maps `N → B` are right multiplications by `Q`.
3. **Gluing** over the Boolean spectrum of the central idempotents (`exists_one_mem`):
   principal generators of `I` (Bezout), and `r ∈ Q` with `t r ∈ B`, `t r t = t` (semihereditary;
   on the stalk this uses left fractions, from Goldie's theorem as in
   `FPFSameSideOre.stalkOre_of_P_51`).

Source: W. D. Burgess, *On nonsingular right FPF rings*,
Comm. Algebra 12 (1984) 1729–1750 (Lemma 1.1, Thm 1.3).  The stalk analysis here avoids
Camillo–Yu and an explicit Morita argument.
-/

namespace FPFExchBez

/-! ### Local idempotents -/

section Local

variable {A : Type u} [Ring A]

/-- If finitely many elements of the corner of a local idempotent sum to `e`, one is a unit of the
corner. -/
theorem exists_unit_of_sum {e : A} (he : IsLocalIdempotent e) {ι' : Type*} (s : Finset ι')
    (v : ι' → A) (hv : ∀ k, e * v k = v k ∧ v k * e = v k) (hs : ∑ k ∈ s, v k = e) :
    ∃ k, ∃ w : A, e * w = w ∧ w * e = w ∧ v k * w = e ∧ w * v k = e := by
  by_contra h
  push Not at h
  have hJ : ∀ k, v k ∈ Ring.jacobson A := fun k => by
    rcases he.mem_jacobson_or_isUnit (v k) (hv k).1 (hv k).2 with hk | ⟨w, h1, h2, h3, h4⟩
    · exact hk
    · exact absurd h4 (h k w h1 h2 h3)
  exact he.not_mem_jacobson (hs ▸ Ideal.sum_mem _ fun k _ => hJ k)

/-- A left invertible element of a local corner is a unit of the corner. -/
theorem unit_of_left_inv {e : A} (he : IsLocalIdempotent e) {y z : A} (hy : e * y = y)
    (hy' : y * e = y) (_hz : e * z = z) (_hz' : z * e = z) (hzy : z * y = e) :
    ∃ w : A, e * w = w ∧ w * e = w ∧ y * w = e ∧ w * y = e := by
  rcases he.mem_jacobson_or_isUnit y hy hy' with hJ | ⟨w, h1, h2, h3, h4⟩
  · exact absurd (hzy ▸ (Ring.jacobson A).mul_mem_left z hJ) he.not_mem_jacobson
  · exact ⟨w, h1, h2, h3, h4⟩

/-- An idempotent of a local corner is `0` or `e`. -/
theorem idem_eq_zero_or {e g : A} (he : IsLocalIdempotent e) (hg : g * g = g) (h1 : e * g = g)
    (h2 : g * e = g) : g = 0 ∨ g = e := by
  rcases he.mem_jacobson_or_isUnit g h1 h2 with hJ | ⟨w, -, -, h3, -⟩
  · exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson hg hJ)
  · refine Or.inr ?_
    calc g = g * (g * w) := by rw [h3, h2]
      _ = e := by rw [← mul_assoc, hg, h3]

end Local

/-! ### Corners of Dedekind finite rings -/

/-- A corner of a Dedekind finite ring is Dedekind finite. -/
theorem corner_mul_eq {S : Type*} [Ring S] [IsDedekindFiniteMonoid S] {f X Y : S}
    (hf : f * f = f) (hX : X * f = X) (hY : f * Y = Y) (hXf : f * X = X) (hYf : Y * f = Y)
    (hXY : X * Y = f) : Y * X = f := by
  have h1 : (X + (1 - f)) * (Y + (1 - f)) = 1 := by
    have : (X + (1 - f)) * (Y + (1 - f)) = X * Y + (X - X * f) + (Y - f * Y) + (1 - f) * (1 - f) := by
      noncomm_ring
    rw [this, hXY, hX, hY, sub_self, sub_self]
    have : (1 - f) * (1 - f) = 1 - f := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hf, sub_self, sub_zero]
    rw [this]; abel
  have h2 := mul_eq_one_symm h1
  have : (Y + (1 - f)) * (X + (1 - f)) = Y * X + (Y - Y * f) + (X - f * X) + (1 - f) * (1 - f) := by
    noncomm_ring
  rw [this, hYf, hXf, sub_self, sub_self, add_zero, add_zero,
    show (1 - f) * (1 - f) = 1 - f by rw [sub_mul, one_mul, mul_sub, mul_one, hf, sub_self,
      sub_zero]] at h2
  calc Y * X = Y * X + (1 - f) - (1 - f) := by abel
    _ = f := by rw [h2]; abel

/-! ### The q-form and the corner of a local idempotent -/

section QForm

variable {A S : Type u} [Ring A] [Ring S] (ι : A →+* S)

/-- **The q-form** (Burgess 1984, Lemma 1.1): every nonzero left ideal
`A a + A b` contains `nₖ = cₖ a + c'ₖ b` and there are `pₖ ∈ S` with `∑ nₖ pₖ = 1` and
`a pₖ, b pₖ ∈ A`. -/
def QF : Prop :=
  ∀ a b : A, (a ≠ 0 ∨ b ≠ 0) → ∃ (n : ℕ) (c c' : Fin n → A) (p : Fin n → S),
    ∑ k, ι (c k * a + c' k * b) * p k = 1 ∧ ∀ k, (∃ y, ι y = ι a * p k) ∧ ∃ y, ι y = ι b * p k

variable {ι}

/-- The key consequence of the q-form: for `a, b` in the corner of a local `e`, not both zero,
some `p ∈ S` maps `a` or `b` to a unit of `eAe` (and both into `eAe`). -/
theorem qf_corner (hι : Function.Injective ι) (hQ : QF ι) {e : A} (he : IsLocalIdempotent e)
    {a b : A} (ha : e * a = a) (hb : e * b = b) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (p : S) (y y' : A), ι y = ι a * p * ι e ∧ ι y' = ι b * p * ι e ∧
      e * y = y ∧ y * e = y ∧ e * y' = y' ∧ y' * e = y' ∧
      ((∃ w : A, e * w = w ∧ w * e = w ∧ y * w = e ∧ w * y = e) ∨
        (∃ w : A, e * w = w ∧ w * e = w ∧ y' * w = e ∧ w * y' = e)) := by
  classical
  have hee := he.isIdempotentElem.eq
  obtain ⟨n, c, c', p, hsum, hp⟩ := hQ a b hab
  choose ya hya using fun k => (hp k).1
  choose yb hyb using fun k => (hp k).2
  -- `e yₖ = yₖ`
  have hya' : ∀ k, e * ya k = ya k := fun k => hι (by rw [map_mul, hya, ← mul_assoc, ← map_mul, ha])
  have hyb' : ∀ k, e * yb k = yb k := fun k => hι (by rw [map_mul, hyb, ← mul_assoc, ← map_mul, hb])
  let v : Fin n ⊕ Fin n → A := fun j => match j with
    | Sum.inl k => e * c k * e * (ya k * e)
    | Sum.inr k => e * c' k * e * (yb k * e)
  have hv : ∀ j, e * v j = v j ∧ v j * e = v j := by
    rintro (k | k) <;> simp only [v] <;> constructor <;>
      simp only [← mul_assoc, hee] <;> simp only [mul_assoc, hee]
  have hs : ∑ j, v j = e := by
    apply hι
    rw [map_sum, Fintype.sum_sum_type]
    simp only [v, map_mul, hya, hyb]
    have : ∀ k, ι e * ι (c k) * ι e * (ι a * p k * ι e) + ι e * ι (c' k) * ι e * (ι b * p k * ι e)
        = ι e * (ι (c k * a + c' k * b) * p k) * ι e := fun k => by
      have hιa : ∀ x, ι e * (ι a * x) = ι a * x := fun x => by rw [← mul_assoc, ← map_mul, ha]
      have hιb : ∀ x, ι e * (ι b * x) = ι b * x := fun x => by rw [← mul_assoc, ← map_mul, hb]
      simp only [map_add, map_mul, mul_add, add_mul, mul_assoc, hιa, hιb]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum, mul_one, ← map_mul, hee]
  obtain ⟨j, w, hw1, hw2, hw3, hw4⟩ := exists_unit_of_sum he Finset.univ v hv (by simpa using hs)
  rcases j with k | k
  · refine ⟨p k, ya k * e, yb k * e, by rw [map_mul, hya], by rw [map_mul, hyb],
      by rw [← mul_assoc, hya'], by rw [mul_assoc, hee], by rw [← mul_assoc, hyb'],
      by rw [mul_assoc, hee], Or.inl ?_⟩
    refine unit_of_left_inv he (by rw [← mul_assoc, hya']) (by rw [mul_assoc, hee])
      (z := w * (e * c k * e)) (by rw [← mul_assoc, hw1]) (by rw [mul_assoc, mul_assoc, hee])
      (by rw [mul_assoc]; exact hw4)
  · refine ⟨p k, ya k * e, yb k * e, by rw [map_mul, hya], by rw [map_mul, hyb],
      by rw [← mul_assoc, hya'], by rw [mul_assoc, hee], by rw [← mul_assoc, hyb'],
      by rw [mul_assoc, hee], Or.inr ?_⟩
    refine unit_of_left_inv he (by rw [← mul_assoc, hyb']) (by rw [mul_assoc, hee])
      (z := w * (e * c' k * e)) (by rw [← mul_assoc, hw1]) (by rw [mul_assoc, mul_assoc, hee])
      (by rw [mul_assoc]; exact hw4)

/-- `V = eAe` is a domain. -/
theorem corner_domain (hι : Function.Injective ι) (hQ : QF ι) {e : A}
    (he : IsLocalIdempotent e) {x z : A} (hx : x * e = x) (hz : e * z = z) (hz0 : z ≠ 0)
    (h : x * z = 0) : x = 0 := by
  obtain ⟨p, y, y', hy, hy', -, -, -, -, hu⟩ := qf_corner hι hQ he hz (mul_zero e) (Or.inl hz0)
  have hy0 : y' = 0 := hι (by rw [hy', map_zero, zero_mul, zero_mul])
  rcases hu with ⟨w, -, -, hw, -⟩ | ⟨w, -, -, hw, -⟩
  · have hxy : x * y = 0 := hι (by rw [map_mul, hy, ← mul_assoc, ← mul_assoc, ← map_mul, h,
      map_zero, zero_mul, zero_mul])
    rw [← hx, ← hw, ← mul_assoc, hxy, zero_mul]
  · exact absurd (by rw [← hw, hy0, zero_mul]) he.ne_zero

/-- One half of the chain step: if `p` makes `a` a unit of `eAe`, then `b ∈ V a`. -/
theorem chain_step [IsDedekindFiniteMonoid S] (hι : Function.Injective ι) {e : A}
    (hee : e * e = e) {a b y y' w : A} {p : S} (ha : a * e = a) (ha' : e * a = a)
    (hb : b * e = b) (hy : ι y = ι a * p * ι e) (hy' : ι y' = ι b * p * ι e) (hy'e : e * y' = y')
    (_hw1 : e * w = w) (hw2 : w * e = w) (hyw : y * w = e) :
    ∃ d : A, e * d = d ∧ d * e = d ∧ b = d * a := by
  have hιee : ι e * ι e = ι e := by rw [← map_mul, hee]
  set Y := ι e * p * ι e * ι w with hYdef
  have hYX : Y * ι a = ι e := by
    refine corner_mul_eq hιee (by rw [← map_mul, ha]) ?_ (by rw [← map_mul, ha'])
      (by rw [hYdef, mul_assoc, ← map_mul, hw2]) ?_
    · simp only [hYdef, ← mul_assoc, hιee]
    · calc ι a * Y = ι a * ι e * p * ι e * ι w := by rw [hYdef]; noncomm_ring
        _ = ι (y * w) := by rw [← map_mul, ha, map_mul, hy]
        _ = ι e := by rw [hyw]
  refine ⟨y' * w, by rw [← mul_assoc, hy'e], by rw [mul_assoc, hw2], hι ?_⟩
  calc ι b = ι b * (Y * ι a) := by rw [hYX, ← map_mul, hb]
    _ = ι b * ι e * p * ι e * ι w * ι a := by rw [hYdef]; noncomm_ring
    _ = ι (y' * w * a) := by rw [← map_mul ι b e, hb, map_mul, map_mul, hy']

/-- `V = eAe` is a left chain ring. -/
theorem corner_chain [IsDedekindFiniteMonoid S] (hι : Function.Injective ι) (hQ : QF ι) {e : A}
    (he : IsLocalIdempotent e) {a b : A} (ha : e * a = a) (ha' : a * e = a) (hb : e * b = b)
    (hb' : b * e = b) :
    (∃ d : A, e * d = d ∧ d * e = d ∧ b = d * a) ∨ (∃ d : A, e * d = d ∧ d * e = d ∧ a = d * b) := by
  have hee := he.isIdempotentElem.eq
  by_cases h0 : a = 0 ∧ b = 0
  · exact Or.inl ⟨0, by simp, by simp, by rw [h0.2, zero_mul]⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by tauto
  obtain ⟨p, y, y', hy, hy', hye, -, hy'e, -, hu⟩ := qf_corner hι hQ he ha hb hab
  rcases hu with ⟨w, hw1, hw2, hw3, -⟩ | ⟨w, hw1, hw2, hw3, -⟩
  · exact Or.inl (chain_step hι hee ha' ha hb' hy hy' hy'e hw1 hw2 hw3)
  · exact Or.inr (chain_step hι hee hb' hb ha' hy' hy hye hw1 hw2 hw3)

/-- Any two local idempotents are isomorphic: `x ∈ eAf`, `y ∈ fAe` with `x y = e`, `y x = f`. -/
theorem exists_iso (hι : Function.Injective ι) (hQ : QF ι) {e f : A} (he : IsLocalIdempotent e)
    (hf : IsLocalIdempotent f) :
    ∃ x y : A, e * x = x ∧ x * f = x ∧ f * y = y ∧ y * e = y ∧ x * y = e ∧ y * x = f := by
  classical
  have hee := he.isIdempotentElem.eq
  have hff := hf.isIdempotentElem.eq
  obtain ⟨n, c, c', p, hsum, hp⟩ := hQ f 0 (Or.inl hf.ne_zero)
  choose ya hya using fun k => (hp k).1
  have hya' : ∀ k, f * ya k = ya k := fun k => hι (by rw [map_mul, hya, ← mul_assoc, ← map_mul, hff])
  let v : Fin n → A := fun k => e * c k * f * (ya k * e)
  have hv : ∀ k, e * v k = v k ∧ v k * e = v k := fun k =>
    ⟨by simp only [v, ← mul_assoc, hee], by simp only [v, mul_assoc, hee]⟩
  have hs : ∑ k ∈ Finset.univ, v k = e := by
    apply hι
    rw [map_sum]
    have : ∀ k, ι (v k) = ι e * (ι (c k * f + c' k * 0) * p k) * ι e := fun k => by
      simp only [v, map_mul, hya, mul_zero, add_zero]
      have hιf : ι f * ι f = ι f := by rw [← map_mul, hff]
      simp only [mul_assoc]; rw [← mul_assoc (ι f) (ι f), hιf]
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one,
      ← map_mul, hee]
  obtain ⟨k, w, hw1, hw2, hw3, hw4⟩ := exists_unit_of_sum he Finset.univ v hv hs
  set α := e * c k * f with hα
  set β := ya k * e with hβ
  have hvk : v k = α * β := rfl
  have hαe : e * α = α := by rw [hα, ← mul_assoc, ← mul_assoc, hee]
  have hαf : α * f = α := by rw [hα, mul_assoc, hff]
  have hβf : f * β = β := by rw [hβ, ← mul_assoc, hya']
  have hβe : β * e = β := by rw [hβ, mul_assoc, hee]
  clear_value α β
  refine ⟨α, β * w, hαe, hαf, by rw [← mul_assoc, hβf], by rw [mul_assoc, hw2],
    by rw [← mul_assoc, ← hvk, hw3], ?_⟩
  have hidem : β * w * α * (β * w * α) = β * w * α := by
    calc β * w * α * (β * w * α) = β * (w * (α * β)) * w * α := by noncomm_ring
      _ = β * w * α := by rw [← hvk, hw4, hβe]
  rcases idem_eq_zero_or hf hidem
      (show f * (β * w * α) = β * w * α by rw [← mul_assoc, ← mul_assoc, hβf])
      (by rw [mul_assoc, hαf]) with h | h
  · exfalso
    refine he.ne_zero ?_
    calc e = (α * β * w) * (α * β * w) := by rw [← hvk, hw3, hee]
      _ = α * (β * w * α) * β * w := by noncomm_ring
      _ = 0 := by rw [h]; noncomm_ring
  · exact h

end QForm

/-! ### `A ≅ Mₘ(eAe)` -/

section Matrix

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- An element of the corner from the two absorption equations. -/
def cornerMk (a : A) (h1 : e * a = a) (h2 : a * e = a) : he.Corner :=
  ⟨a, (Subsemigroup.mem_corner_iff he).mpr ⟨h1, h2⟩⟩

/-- The inclusion of the corner, as an additive map. -/
def cornerCoe : he.Corner →+ A where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem corner_mem (x : he.Corner) : e * x.val = x.val ∧ x.val * e = x.val :=
  (Subsemigroup.mem_corner_iff he).mp x.property

variable {m : ℕ} {x y : Fin m → A} (hx : ∀ i, x i * e = x i) (hy : ∀ i, e * y i = y i)
  (hyx : ∀ i j, y i * x j = if i = j then e else 0) (hsum : ∑ i, x i * y i = 1)

include hx hy hyx hsum in
/-- **`A ≅ Mₘ(eAe)`**, from `x i ∈ A e`, `y i ∈ e A` with `y i x j = δᵢⱼ e` and `∑ x i y i = 1`. -/
noncomputable def matrixEquiv : A ≃+* Matrix (Fin m) (Fin m) he.Corner where
  toFun a i j := cornerMk he (y i * a * x j) (by rw [← mul_assoc, ← mul_assoc, hy])
    (by rw [mul_assoc, hx])
  invFun M := ∑ i, ∑ j, x i * (M i j).val * y j
  left_inv a := by
    change ∑ i, ∑ j, x i * (y i * a * x j) * y j = a
    calc ∑ i, ∑ j, x i * (y i * a * x j) * y j = ∑ i, ∑ j, x i * y i * a * (x j * y j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by noncomm_ring
      _ = (∑ i, x i * y i) * a * ∑ j, x j * y j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = a := by rw [hsum, one_mul, mul_one]
  right_inv M := by
    funext i j
    apply Subtype.ext
    change y i * (∑ k, ∑ l, x k * (M k l).val * y l) * x j = (M i j).val
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_eq_single j]
    · rw [show y i * (x i * (M i j).val * y j) * x j = (y i * x i) * (M i j).val * (y j * x j) by
        noncomm_ring, hyx, hyx]
      simp only [↓reduceIte]
      rw [(corner_mem he _).1, (corner_mem he _).2]
    · intro l _ hl
      rw [show y i * (x i * (M i l).val * y l) * x j = (y i * x i) * (M i l).val * (y l * x j) by
        noncomm_ring, hyx l j]
      simp only [hl, ↓reduceIte, mul_zero]
    · simp
    · intro k _ hk
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [show y i * (x k * (M k l).val * y l) * x j = (y i * x k) * (M k l).val * (y l * x j) by
        noncomm_ring, hyx i k]
      simp only [Ne.symm hk, ↓reduceIte, zero_mul]
    · simp
  map_mul' a b := by
    funext i j
    apply Subtype.ext
    change y i * (a * b) * x j = (cornerCoe he) (∑ k, _)
    rw [map_sum]
    change _ = ∑ k, y i * a * x k * (y k * b * x j)
    calc y i * (a * b) * x j = y i * a * (∑ k, x k * y k) * b * x j := by
          rw [hsum, mul_one]; noncomm_ring
      _ = ∑ k, y i * a * x k * (y k * b * x j) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by noncomm_ring
  map_add' a b := by
    funext i j
    apply Subtype.ext
    change y i * (a + b) * x j = y i * a * x j + y i * b * x j
    noncomm_ring

end Matrix

/-! ### Left chain domains -/

section Chain

variable {D : Type u} [Ring D] (hch : ∀ a b : D, (∃ d, a = d * b) ∨ (∃ d, b = d * a))
include hch

/-- A left chain ring is left Bezout. -/
theorem isBezout_of_chain : IsBezout D := by
  classical
  refine ⟨fun I hI => ?_⟩
  obtain ⟨s, rfl⟩ := hI
  have hprin : ∀ t : Finset D, ∃ g, Ideal.span (t : Set D) = Ideal.span {g} := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a t _ ih =>
      obtain ⟨g, hg⟩ := ih
      rw [Finset.coe_insert, Ideal.span_insert, hg]
      rcases hch a g with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · exact ⟨g, sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mul_mem_left _ d (Ideal.mem_span_singleton_self g))))⟩
      · exact ⟨a, sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.mul_mem_left _ d (Ideal.mem_span_singleton_self a))))⟩
  obtain ⟨g, hg⟩ := hprin s
  exact ⟨g, hg⟩

/-- A left chain ring has finite (indeed `≤ 1`) left uniform dimension. -/
theorem P_85_left_of_chain : P_85.left D := by
  rintro ⟨f, hf, hind⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hf 0)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hf 1)
  have hdis : Disjoint (f 0) (f 1) := hind.pairwiseDisjoint (by decide : (0 : ℕ) ≠ 1)
  rcases hch a b with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact ha0 (Submodule.disjoint_def.mp hdis _ ha (Submodule.smul_mem _ d hb))
  · exact hb0 (Submodule.disjoint_def.mp hdis _ (Submodule.smul_mem _ d ha) hb)

end Chain

/-! ### The stalk algebra -/

section StalkProps

variable {A S : Type u} [Ring A] [Ring S] {ι : A →+* S}

/-- **The stalk algebra.**  If `A ↪ S` with `S` Dedekind finite, `A` semipotent and orthogonally
finite, and the q-form holds, then `A ≅ Mₘ(V)` with `V` a left chain domain; hence `A` is left
Bezout, left semihereditary and of finite left uniform dimension. -/
theorem stalk_props [IsDedekindFiniteMonoid S] (hι : Function.Injective ι) (hQ : QF ι)
    (hI0 : IsSemipotentRing A) (horth : ¬ ∃ f : ℕ → A, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0) :
    IsBezout A ∧ P_71.left A ∧ P_85.left A := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨⟨fun I _ => ⟨0, Subsingleton.elim _ _⟩⟩, fun I _ => SPFPF.projective_of_subsingleton I,
      ?_⟩
    rintro ⟨f, hf, -⟩
    exact hf 0 (Subsingleton.elim _ _)
  obtain ⟨l, hprim, hpair, -, hlsum⟩ := exists_splitsIntoPrimitives_one horth
  have hloc : ∀ a ∈ l, IsLocalIdempotent a := fun a ha =>
    isLocalIdempotent_of_isPrimitiveIdempotent hI0 (hprim a ha)
  set m := l.length with hmdef
  let ε : Fin m → A := fun i => l[i]
  have hsum : ∑ i, ε i = 1 := by
    change ∑ i : Fin l.length, l[(i : ℕ)] = 1
    rw [Fin.sum_univ_getElem, hlsum]
  have hlocε : ∀ i, IsLocalIdempotent (ε i) := fun i => hloc _ (List.getElem_mem _)
  have hort : ∀ i j, i ≠ j → ε i * ε j = 0 := by
    intro i j hij
    rw [List.pairwise_iff_getElem] at hpair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (hpair i j i.isLt j.isLt h).1
    · exact (hpair j i j.isLt i.isLt h).2
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : ∑ i : Fin m, ε i = 0 := by
        rw [Finset.univ_eq_empty_iff.mpr (by rw [h]; exact Fin.isEmpty'), Finset.sum_empty]
      exact one_ne_zero (hsum.symm.trans this)
    · exact h
  set i₀ : Fin m := ⟨0, hm⟩
  set e := ε i₀ with hedef
  have he := hlocε i₀
  have hei := he.isIdempotentElem
  choose x y hx1 hx2 hy1 hy2 hxy hyx using fun i => exists_iso hι hQ (hlocε i) he
  have hyx' : ∀ i j, y i * x j = if i = j then e else 0 := by
    intro i j
    split_ifs with h
    · subst h; exact hyx i
    · rw [← hy2 i, ← hx1 j, show y i * ε i * (ε j * x j) = y i * (ε i * ε j) * x j by noncomm_ring,
        hort i j h, mul_zero, zero_mul]
  have hsum' : ∑ i, x i * y i = 1 := by simp only [hxy, hsum]
  let φ := matrixEquiv hei hx2 hy1 hyx' hsum'
  -- the corner is a left chain domain
  have hdom : ∀ a b : hei.Corner, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · exact Or.inr hb
    · refine Or.inl (Subtype.ext ?_)
      exact corner_domain hι hQ he (corner_mem hei a).2 (corner_mem hei b).1
        (fun h => hb (Subtype.ext h)) (congrArg Subtype.val hab)
  have hch : ∀ a b : hei.Corner, (∃ d, a = d * b) ∨ (∃ d, b = d * a) := by
    intro a b
    rcases corner_chain hι hQ he (corner_mem hei a).1 (corner_mem hei a).2 (corner_mem hei b).1
        (corner_mem hei b).2 with ⟨d, hd1, hd2, hd⟩ | ⟨d, hd1, hd2, hd⟩
    · exact Or.inr ⟨cornerMk hei d hd1 hd2, Subtype.ext hd⟩
    · exact Or.inl ⟨cornerMk hei d hd1 hd2, Subtype.ext hd⟩
  have hV67 : IsBezout hei.Corner := isBezout_of_chain hch
  have hV71 : P_71.left hei.Corner := SPFPF.P_71_left_of_chain_domain hdom hch
  have hV85 : P_85.left hei.Corner := P_85_left_of_chain hch
  refine ⟨?_, ?_, ?_⟩
  · have : IsBezout (Matrix (Fin m) (Fin m) hei.Corner) := IsBezout.matrix m
    exact IsBezout.of_bijective φ.symm.toRingHom φ.symm.bijective
  · exact P_71.well_defined φ.symm (MP_2_P_71 m hm hV71)
  · exact P_85.well_defined φ.symm (MP_2_P_85 m hm hV85)

end StalkProps

/-! ### The global ring: extension of maps, compactness, stalk facts -/

section Global

open MaxLeftQuotientRing FPFQuot FPFSemiprimeOre FPFSameSideOre

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-- **Compactness of the Pierce spectrum.**  A join-closed set of central idempotents containing
`0` and, for every maximal ideal `𝔪` of the centre, an element outside `𝔪`, contains `1`. -/
theorem one_mem_of_local (E : Set (Subring.center B)) (hidem : ∀ z ∈ E, z * z = z) (h0 : 0 ∈ E)
    (hjoin : ∀ z₁ ∈ E, ∀ z₂ ∈ E, z₁ + z₂ - z₁ * z₂ ∈ E)
    (hloc : ∀ 𝔪 : Ideal (Subring.center B), 𝔪.IsMaximal → ∃ z ∈ E, z ∉ 𝔪) : 1 ∈ E := by
  classical
  have hEfin : ∀ F : Finset (Subring.center B), ↑F ⊆ E → ∃ e ∈ E, ∀ f ∈ F, f * e = f := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨0, h0, by simp⟩
    | insert f F hf ih =>
      intro hFE
      obtain ⟨e, he, hFe⟩ := ih fun x hx => hFE (Finset.mem_insert_of_mem hx)
      have hfE : f ∈ E := hFE (Finset.mem_insert_self f F)
      refine ⟨e + f - e * f, hjoin e he f hfE, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · linear_combination (1 - e) * hidem x hfE
      · linear_combination (1 - f) * hFe x hx
  by_contra h1
  have h1' : (1 : Subring.center B) ∉ Ideal.span E := by
    intro h
    obtain ⟨F, hFE, hF⟩ := Submodule.mem_span_finite_of_mem_span h
    obtain ⟨e, he, hFe⟩ := hEfin F hFE
    have key : ∀ y ∈ Submodule.span (Subring.center B) (↑F : Set (Subring.center B)),
        y * e = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hFe x hx
      | zero => rw [zero_mul]
      | add x y _ _ hx hy => rw [add_mul, hx, hy]
      | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx]
    have he1 : e = 1 := by simpa using key 1 hF
    exact h1 (he1 ▸ he)
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1')
  obtain ⟨z, hz, hzm⟩ := hloc 𝔪 h𝔪
  exact hzm (hle (Ideal.subset_span hz))

/-- Gluing two central idempotents: `z₁ ∨ z₂ = z₁ + z₂ (1 - z₁)`, orthogonal pieces. -/
theorem join_pieces {z₁ z₂ : Subring.center B} (h₁ : z₁ * z₁ = z₁) (h₂ : z₂ * z₂ = z₂) :
    (z₂ * (1 - z₁)) * (z₂ * (1 - z₁)) = z₂ * (1 - z₁) ∧ z₁ * (z₂ * (1 - z₁)) = 0 ∧
      z₁ + z₂ - z₁ * z₂ = z₁ + z₂ * (1 - z₁) := by
  refine ⟨by linear_combination (1 - z₁) ^ 2 * h₂ + z₂ * h₁, by
    linear_combination -z₂ * h₁, by ring⟩

/-- A vanishing on the stalk at a maximal `𝔪` is killed by a central idempotent outside `𝔪`. -/
theorem kill {𝔪 : Ideal (Subring.center B)} (h𝔪 : 𝔪.IsMaximal) {q : Q}
    (h : stalkπ 𝔪 q = 0) : ∃ ζ : Subring.center B, ζ * ζ = ζ ∧ ζ ∉ 𝔪 ∧ q * ofCenter ζ = 0 := by
  obtain ⟨z, hz, hzm, hq⟩ := (stalkπ_eq_zero_iff 𝔪 _).mp h
  refine ⟨1 - z, by linear_combination hz, fun hm => h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr
    (by simpa using 𝔪.add_mem hm hzm)), ?_⟩
  rw [map_sub, map_one, mul_sub, mul_one, hq, sub_self]

/-- Two vanishings at once. -/
theorem kill₂ {𝔪 : Ideal (Subring.center B)} (h𝔪 : 𝔪.IsMaximal) {q q' : Q}
    (h : stalkπ 𝔪 q = 0) (h' : stalkπ 𝔪 q' = 0) : ∃ ζ : Subring.center B, ζ * ζ = ζ ∧ ζ ∉ 𝔪 ∧
      q * ofCenter ζ = 0 ∧ q' * ofCenter ζ = 0 := by
  have := h𝔪.isPrime
  obtain ⟨ζ₁, h₁, m₁, e₁⟩ := kill h𝔪 h
  obtain ⟨ζ₂, h₂, m₂, e₂⟩ := kill h𝔪 h'
  refine ⟨ζ₁ * ζ₂, by linear_combination ζ₂ ^ 2 * h₁ + ζ₁ * h₂, fun hm => ?_, ?_, ?_⟩
  · rcases this.mem_or_mem hm with h | h
    · exact m₁ h
    · exact m₂ h
  · rw [map_mul, ← mul_assoc, e₁, zero_mul]
  · rw [mul_comm, map_mul, ← mul_assoc, e₂, zero_mul]

/-- Finitely many vanishings at once. -/
theorem kill_fin {𝔪 : Ideal (Subring.center B)} (h𝔪 : 𝔪.IsMaximal) {n : ℕ} {q : Fin n → Q}
    (h : ∀ i, stalkπ 𝔪 (q i) = 0) : ∃ ζ : Subring.center B, ζ * ζ = ζ ∧ ζ ∉ 𝔪 ∧
      ∀ i, q i * ofCenter ζ = 0 := by
  induction n with
  | zero => exact ⟨1, by simp, fun hm => h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr hm),
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨ζ, hζ, hζm, hq⟩ := ih (q := fun i => q i.castSucc) fun i => h _
    obtain ⟨ζ', hζ', hζ'm, hq', -⟩ := kill₂ h𝔪 (h (Fin.last n)) (map_zero (stalkπ 𝔪))
    have := h𝔪.isPrime
    refine ⟨ζ * ζ', by linear_combination ζ' ^ 2 * hζ + ζ * hζ', fun hm => ?_, fun i => ?_⟩
    · rcases this.mem_or_mem hm with h | h
      · exact hζm h
      · exact hζ'm h
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [mul_comm, map_mul, ← mul_assoc, hq', zero_mul]
      · rw [map_mul, ← mul_assoc, hq i, zero_mul]

theorem P_47_of_surjective {R T : Type*} [Ring R] [Ring T] (f : R →+* T)
    (hf : Function.Surjective f) (h : P_47 R) : P_47 T := by
  intro a b hab
  obtain ⟨a', rfl⟩ := hf a
  have hb : b = f (1 - a') := by rw [map_sub, map_one, ← hab]; abel
  obtain ⟨r, s, hr, hs, hrs⟩ := h a' (1 - a') (by abel)
  refine ⟨f r, f s, ?_, ?_, ?_⟩
  · have := hr.map f; rwa [map_mul] at this
  · rw [hb]; have := hs.map f; rwa [map_mul] at this
  · rw [hb, ← map_mul, ← map_mul, ← map_add, hrs, map_one]

/-! ### The stalk -/

variable (𝔪 : Ideal (Subring.center B))

/-- The image `A` of `B` in the Pierce stalk `S = Q / I_𝔪`. -/
abbrev stalkA : Subring (stalkIdeal 𝔪).ringCon.Quotient := ((stalkπ 𝔪).comp ofRing).range

/-- **The q-form on the stalk** (Burgess 1984, Lemma 1.1). -/
theorem qf_stalk (hsp : P_11 B) (hfpf : P_79.{u}.left B) [𝔪.IsPrime] :
    QF (stalkA 𝔪).subtype := by
  classical
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab
  set π := stalkπ 𝔪 with hπ
  let L : Submodule B B := Submodule.span B {a, b}
  let T : Submodule B B := Submodule.span B {x | ∃ i ∈ L, ∃ r, x = i * r}
  have hT : ∀ t ∈ T, ∀ r, t * r ∈ T := by
    intro t ht r
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, s, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, hi, s * r, by rw [mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact T.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact T.smul_mem a hx
  obtain ⟨g, hgg, hgc, hTg, hl⟩ := exists_central_of_twoSided hsp hfpf T hT
  have hIT : ∀ i ∈ L, i ∈ T := fun i hi => Submodule.subset_span ⟨i, hi, 1, (mul_one i).symm⟩
  let N : Submodule B B := L ⊔ Submodule.span B {1 - g}
  have hfaith : ∀ r : B, (∀ y ∈ N, r * y = 0) → r = 0 := by
    intro r hr
    have hr1 : r * (1 - g) = 0 :=
      hr _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hrI : ∀ i ∈ L, r * i = 0 := fun i hi => hr i (Submodule.mem_sup_left hi)
    refine hl r (by rw [mul_sub, mul_one, sub_eq_zero] at hr1; exact hr1.symm) fun t ht => ?_
    suffices h : ∀ a, r * (a * t) = 0 by simpa using h 1
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, s, rfl⟩ := hx
      intro a
      have h := hrI _ (L.smul_mem a hi)
      rw [smul_eq_mul] at h
      rw [← mul_assoc a i s, ← mul_assoc, h, zero_mul]
    | zero => simp
    | add x y _ _ hx hy => intro a; rw [mul_add, mul_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc a b x]; exact hx (a * b)
  have hNfg : N.FG := Submodule.FG.sup (Submodule.fg_span (Set.toFinite _))
    (Submodule.fg_span_singleton _)
  have hfin : Module.Finite B N := Module.Finite.iff_fg.mpr hNfg
  have hfs : FaithfulSMul B N := ⟨fun {r₁ r₂} h => by
    rw [← sub_eq_zero]
    refine hfaith _ fun y hy => ?_
    have := congrArg Subtype.val (h ⟨y, hy⟩)
    simp only [SetLike.val_smul, smul_eq_mul] at this
    rw [sub_mul, this, sub_self]⟩
  obtain ⟨n, f, hf⟩ := hfpf N hfin hfs
  obtain ⟨c, hc⟩ := hf 1
  let fk : Fin n → (N →ₗ[B] B) := fun k => f ∘ₗ LinearMap.single B (fun _ => N) k
  have hsum : ∑ k, fk k (c k) = 1 := by
    rw [← hc]
    conv_rhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    rfl
  choose δ hδ using fun k => exists_mul_eq_of_linearMap hns N (fk k)
  have haL : a ∈ L := Submodule.subset_span (by simp)
  have hbL : b ∈ L := Submodule.subset_span (by simp)
  have haN : a ∈ N := Submodule.mem_sup_left haL
  have hbN : b ∈ N := Submodule.mem_sup_left hbL
  -- the central idempotent `g` is `1` on the stalk
  let gc : Subring.center B := ⟨g, Subring.mem_center_iff.mpr fun x => hgc x⟩
  have hgc2 : gc * gc = gc := Subtype.ext hgg
  have hgm : gc ∉ 𝔪 := by
    intro hm
    have hz : ∀ x ∈ L, π (ofRing x) = 0 := fun x hx =>
      (stalkπ_eq_zero_iff 𝔪 _).mpr ⟨gc, hgc2, hm, by
        rw [ofCenter_apply, ← map_mul]; exact congrArg _ (hTg x (hIT x hx))⟩
    rcases hab with h | h
    · exact h (Subtype.ext (hz a haL))
    · exact h (Subtype.ext (hz b hbL))
  have hg1 : π (ofRing g) = 1 := stalkπ_ofCenter_of_notMem 𝔪 hgc2 hgm
  have hπg : ∀ γ : B, π (ofRing (γ * (1 - g))) = 0 := fun γ => by
    rw [map_mul, map_mul, map_sub, map_one, map_sub, map_one, hg1, sub_self, mul_zero]
  -- decompose `c k`
  have hdec : ∀ k, ∃ α β γ : B, (c k : B) = α * a + β * b + γ * (1 - g) := by
    intro k
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (c k).property
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hy
    obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨α, β, γ, by rw [← hyz]; simp only [smul_eq_mul]⟩
  choose α β γ hαβγ using hdec
  refine ⟨n, fun k => ⟨π (ofRing (α k)), α k, rfl⟩, fun k => ⟨π (ofRing (β k)), β k, rfl⟩,
    fun k => π (δ k), ?_, fun k => ⟨⟨⟨π (ofRing (fk k ⟨a, haN⟩)), _, rfl⟩, ?_⟩,
      ⟨⟨π (ofRing (fk k ⟨b, hbN⟩)), _, rfl⟩, ?_⟩⟩⟩
  · have hk : ∀ k, π (ofRing (α k)) * π (ofRing a) + π (ofRing (β k)) * π (ofRing b) =
        π (ofRing (c k)) := fun k => by
      rw [hαβγ k, map_add, map_add (stalkπ 𝔪), hπg, add_zero, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul]
    simp only [Subring.coe_subtype, Subring.coe_add, Subring.coe_mul, RingHom.comp_apply]
    calc _ = ∑ k, π (ofRing (c k : B) * δ k) := Finset.sum_congr rfl fun k _ => by
          rw [map_mul]; exact congrArg (· * π (δ k)) (hk k)
      _ = 1 := by simp only [hδ, ← map_sum, hsum, map_one]
  · simp only [Subring.coe_subtype, RingHom.comp_apply]
    rw [← map_mul, hδ k ⟨a, haN⟩]
  · simp only [Subring.coe_subtype, RingHom.comp_apply]
    rw [← map_mul, hδ k ⟨b, hbN⟩]

/-- **The stalk algebra of a semiprime exchange left FPF ring**: the image `A` of `B` in the
stalk at a prime `𝔪` is left Bezout, left semihereditary and of finite left uniform dimension. -/
theorem stalk_ok (hsp : P_11 B) (h47 : P_47 B) (hfpf : P_79.{u}.left B) [𝔪.IsPrime] :
    IsBezout (stalkA 𝔪) ∧ P_71.left (stalkA 𝔪) ∧ P_85.left (stalkA 𝔪) := by
  have := isSemisimpleRing_stalk 𝔪 hsp hfpf
  set φ := (stalkπ 𝔪).comp (ofRing : B →+* Q)
  have h47A : P_47 (stalkA 𝔪) := P_47_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective h47
  have hI0 : IsSemipotentRing (stalkA 𝔪) := isSemipotentRing_iff.mpr (T_377.mp (T_378 h47A)).1
  have horth : ¬ ∃ f : ℕ → stalkA 𝔪, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
    rintro ⟨f, hf, hf0⟩
    refine not_isNoetherianRing_of_orthogonalIdempotents (R := (stalkIdeal 𝔪).ringCon.Quotient)
      (e := fun n => (f n : _)) ⟨fun n => ?_, fun i j hij => ?_⟩
      (fun n h => hf0 n (Subtype.ext h)) inferInstance
    · exact congrArg Subtype.val (hf.idem n).eq
    · exact congrArg Subtype.val (hf.ortho hij)
  exact stalk_props Subtype.val_injective (qf_stalk 𝔪 hsp hfpf) hI0 horth

/-- The stalk Ore condition from finite left uniform dimension (Goldie), as in
`FPFSameSideOre.stalkOre_of_P_51`. -/
theorem stalkOre_of_P_85 (hsp : P_11 B) (hfpf : P_79.{u}.left B) [𝔪.IsPrime]
    (hdim : P_85.left (stalkA 𝔪)) : StalkOre 𝔪 := by
  rintro c t ⟨v, htv, hvt⟩
  have := isSemisimpleRing_stalk 𝔪 hsp hfpf
  set φ : B →+* (stalkIdeal 𝔪).ringCon.Quotient := (stalkπ 𝔪).comp ofRing with hφ
  have hφa : ∀ x, stalkπ 𝔪 (ofRing x) = φ x := fun _ => rfl
  simp only [hφa] at htv hvt ⊢
  let A := φ.range
  have hspA : P_11 A := by
    rintro ⟨_, r, rfl⟩ hy
    refine Subtype.ext (stalk_semiprime 𝔪 hsp hfpf r fun y => ?_)
    have := congrArg Subtype.val (hy ⟨φ y, y, rfl⟩)
    simpa [hφa] using this
  have haccA := wellFoundedGT_leftAnnihilatorPoset_subring A
  have hdimA : P_85.left A := hdim
  have hts : (⟨φ t, t, rfl⟩ : A) ∈ nonZeroDivisors A := by
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · have h := congrArg Subtype.val hy
      simp only [Subring.coe_mul, Subring.coe_zero] at h ⊢
      rw [← one_mul (y : (stalkIdeal 𝔪).ringCon.Quotient), ← hvt, mul_assoc, h, mul_zero]
    · have h := congrArg Subtype.val hy
      simp only [Subring.coe_mul, Subring.coe_zero] at h ⊢
      rw [← mul_one (y : (stalkIdeal 𝔪).ringCon.Quotient), ← htv, ← mul_assoc, h, zero_mul]
  obtain ⟨⟨u', hu'⟩, w', huw⟩ := Goldie.exists_ore hspA haccA hdimA ⟨φ c, c, rfl⟩ ⟨_, hts⟩
  obtain ⟨u, hu⟩ := u'.property
  obtain ⟨w, hw⟩ := w'.property
  refine ⟨u, w, ?_, fun a ha => ?_⟩
  · have := congrArg Subtype.val huw
    simp only [Subring.coe_mul] at this
    rw [map_mul, map_mul, hu, hw, this]
  · have h0 : u' * ⟨φ a, a, rfl⟩ = 0 := Subtype.ext (by
      simp only [Subring.coe_mul, Subring.coe_zero]; rw [← hu, ← map_mul]; exact ha)
    have := (mem_nonZeroDivisors_iff.mp hu').1 _ h0
    exact congrArg Subtype.val this

/-- **Left fractions on the stalk**: every `s ∈ S` has `u s ∈ A` with `u ∈ A` left invertible in
`S`. -/
theorem left_frac (hsp : P_11 B) (hfpf : P_79.{u}.left B) (hst : StalkOre 𝔪)
    (s : (stalkIdeal 𝔪).ringCon.Quotient) : ∃ (u w : B) (v : Q),
      stalkπ 𝔪 (v * ofRing u) = 1 ∧ stalkπ 𝔪 (ofRing u) * s = stalkπ 𝔪 (ofRing w) := by
  obtain ⟨q, rfl⟩ := stalkπ_surjective 𝔪 s
  obtain ⟨t, c, v0, hc, hv0, htv0⟩ := exists_frac hsp hfpf q
  obtain ⟨u, w, huw, hu⟩ := hst c t
    ⟨v0, by rw [← map_mul, htv0, map_one], by rw [← map_mul, hv0, map_one]⟩
  obtain ⟨v, hv⟩ := exists_left_inv_stalk 𝔪 hsp hfpf hu
  refine ⟨u, w, v, hv, ?_⟩
  have : ofRing u * q = ofRing (u * c) * v0 := by
    rw [map_mul, ← hc, mul_assoc, mul_assoc, htv0, mul_one]
  rw [← map_mul, this, map_mul, huw, ← map_mul, map_mul (ofRing : B →+* Q) w t, mul_assoc, htv0,
    mul_one]

/-! ### Gluing -/

omit 𝔪 in
theorem glue_eq {Z W a d₁ d₂ t₁ t₂ : B} (hZ : Z * Z = Z) (hW : W * W = W) (hZW : Z * W = 0)
    (hZc : ∀ x, x * Z = Z * x) (hWc : ∀ x, x * W = W * x) (h₁ : a * Z = d₁ * t₁)
    (h₂ : a * W = d₂ * t₂ * W) : a * (Z + W) = (d₁ * Z + d₂ * W) * (t₁ * Z + t₂ * W) := by
  have hWZ : W * Z = 0 := by rw [hZc W, hZW]
  calc a * (Z + W) = a * Z * Z + a * W := by rw [mul_assoc, hZ, mul_add]
    _ = d₁ * t₁ * Z + d₂ * t₂ * W := by rw [h₁, h₂]
    _ = d₁ * t₁ * (Z * Z) + d₁ * t₂ * (Z * W) + d₂ * t₁ * (W * Z) + d₂ * t₂ * (W * W) := by
        rw [hZ, hW, hZW, hWZ]; noncomm_ring
    _ = d₁ * (t₁ * Z) * Z + d₁ * (t₂ * Z) * W + d₂ * (t₁ * W) * Z + d₂ * (t₂ * W) * W := by
        noncomm_ring
    _ = (d₁ * Z + d₂ * W) * (t₁ * Z + t₂ * W) := by
        rw [show (d₁ * Z + d₂ * W) * (t₁ * Z + t₂ * W) = d₁ * (Z * t₁) * Z + d₁ * (Z * t₂) * W +
          d₂ * (W * t₁) * Z + d₂ * (W * t₂) * W by noncomm_ring, ← hZc t₁, ← hZc t₂, ← hWc t₁,
          ← hWc t₂]

omit 𝔪 in
theorem center_comm (z : Subring.center B) (x : B) : x * z = z * x :=
  (Subring.mem_center_iff.mp z.property x)

omit 𝔪 in
/-- **Semiprime + exchange + left FPF ⟹ left Bezout.** -/
theorem isBezout (hsp : P_11 B) (h47 : P_47 B) (hfpf : P_79.{u}.left B) : IsBezout B := by
  classical
  refine ⟨fun I hI => ?_⟩
  obtain ⟨n, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  set I := Submodule.span B (Set.range a) with hIdef
  let E : Set (Subring.center B) :=
    {z | z * z = z ∧ ∃ t ∈ I, ∀ i, ∃ d, a i * z = d * t}
  have h1 : (1 : Subring.center B) ∈ E := by
    refine one_mem_of_local E (fun z hz => hz.1) ⟨by simp, 0, I.zero_mem, fun i => ⟨0, by simp⟩⟩
      ?_ ?_
    · rintro z₁ ⟨h₁, t₁, ht₁, hd₁⟩ z₂ ⟨h₂, t₂, ht₂, hd₂⟩
      obtain ⟨hW, hZW, hJ⟩ := join_pieces h₁ h₂
      refine ⟨join_idem h₁ h₂, t₁ * z₁ + t₂ * ↑(z₂ * (1 - z₁)), ?_, fun i => ?_⟩
      · rw [center_comm, center_comm _ t₂]
        exact I.add_mem (I.smul_mem _ ht₁) (I.smul_mem _ ht₂)
      obtain ⟨d₁, e₁⟩ := hd₁ i
      obtain ⟨d₂, e₂⟩ := hd₂ i
      refine ⟨d₁ * z₁ + d₂ * ↑(z₂ * (1 - z₁)), ?_⟩
      rw [hJ, Subring.coe_add]
      refine glue_eq (congrArg Subtype.val h₁) (congrArg Subtype.val hW)
        (congrArg Subtype.val hZW) (center_comm _) (center_comm _) e₁ ?_
      have hz2W : (z₂ : B) * ↑(z₂ * (1 - z₁)) = ↑(z₂ * (1 - z₁)) := by
        rw [← Subring.coe_mul, ← mul_assoc, h₂]
      rw [← hz2W, ← mul_assoc, e₂, mul_assoc, hz2W, ← mul_assoc]
    · intro 𝔪 h𝔪
      have := h𝔪.isPrime
      obtain ⟨hbez, -, -⟩ := stalk_ok 𝔪 hsp h47 hfpf
      set φ := (stalkπ 𝔪).comp (ofRing : B →+* Q) with hφ
      let ā : Fin n → stalkA 𝔪 := fun i => ⟨φ (a i), a i, rfl⟩
      obtain ⟨τ, hτ⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span (Set.range ā))
        (Submodule.fg_span (Set.finite_range _))).principal
      have hτmem : τ ∈ Ideal.span (Set.range ā) := by
        rw [hτ]; exact Submodule.mem_span_singleton_self τ
      obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hτmem
      have hδ : ∀ i, ∃ δ : stalkA 𝔪, δ * τ = ā i := fun i => by
        have : ā i ∈ Ideal.span (Set.range ā) := Submodule.subset_span ⟨i, rfl⟩
        rw [hτ] at this
        obtain ⟨δ, hδ⟩ := Submodule.mem_span_singleton.mp this
        exact ⟨δ, hδ⟩
      choose δ hδ using hδ
      choose c hc using fun i => (γ i).property
      choose d hd using fun i => (δ i).property
      set t := ∑ i, c i * a i with htdef
      have htI : t ∈ I := Submodule.sum_mem _ fun i _ =>
        I.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      have hφt : φ t = (τ : _) := by
        rw [htdef, map_sum, ← hγ, AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hc i]; rfl
      have hq : ∀ i, stalkπ 𝔪 (ofRing (a i - d i * t)) = 0 := fun i => by
        change φ (a i - d i * t) = 0
        rw [map_sub, map_mul, hd i, hφt, ← Subring.coe_mul, hδ i, sub_self]
      obtain ⟨ζ, hζ, hζm, hζq⟩ := kill_fin h𝔪 hq
      refine ⟨ζ, ⟨hζ, t * ζ, by rw [center_comm]; exact I.smul_mem _ htI, fun i => ⟨d i, ?_⟩⟩,
        hζm⟩
      have := hζq i
      rw [ofCenter_apply, ← map_mul, ← map_zero ofRing] at this
      have := ofRing_injective this
      rw [sub_mul, sub_eq_zero] at this
      rw [this, mul_assoc]
  obtain ⟨-, t, ht, hd⟩ := h1
  choose d hd using hd
  refine ⟨t, le_antisymm (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)⟩
  rintro _ ⟨i, rfl⟩
  have := hd i
  rw [OneMemClass.coe_one, mul_one] at this
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)

omit 𝔪 in
/-- **Projectivity of `B t`** from `r ∈ Q` with `t r ∈ B` and `t r t = t`: `B t ≅ B (t r)`, a direct
summand of `B`. -/
theorem projective_span {t b : B} {r : Q} (hb : ofRing t * r = ofRing b)
    (htr : ofRing t * r * ofRing t = ofRing t) : Module.Projective B (Submodule.span B {t}) := by
  classical
  have hex : ∀ x : Submodule.span B {t}, ∃ y : B, ofRing (x : B) * r = ofRing y := by
    rintro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c * b, ?_⟩
    change ofRing x * r = _
    rw [← hc, smul_eq_mul, map_mul, mul_assoc, hb, map_mul]
  choose ψf hψf using hex
  let ψ : Submodule.span B {t} →ₗ[B] B :=
    { toFun := ψf
      map_add' := fun x y => ofRing_injective (by
        rw [map_add, ← hψf, ← hψf, ← hψf, Submodule.coe_add, map_add, add_mul])
      map_smul' := fun c x => ofRing_injective (by
        rw [← hψf, RingHom.id_apply, smul_eq_mul, map_mul, ← hψf, SetLike.val_smul, smul_eq_mul,
          map_mul, mul_assoc]) }
  let π : B →ₗ[B] Submodule.span B {t} :=
    (LinearMap.toSpanSingleton B B t).codRestrict _ fun c =>
      Submodule.smul_mem _ c (Submodule.mem_span_singleton_self t)
  refine Module.Projective.of_split ψ π (LinearMap.ext fun x => Subtype.ext ?_)
  change ψf x * t = x
  obtain ⟨x, hx⟩ := x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  refine ofRing_injective ?_
  rw [map_mul, ← hψf]
  change ofRing x * r * ofRing t = ofRing x
  rw [← hc, smul_eq_mul, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (ofRing t) r, htr]

omit 𝔪 in
/-- Every `t ∈ B` has `r ∈ Q` with `t r ∈ B` and `t r t = t`. -/
theorem exists_reg (hsp : P_11 B) (h47 : P_47 B) (hfpf : P_79.{u}.left B) (t : B) :
    ∃ r : Q, (∃ b, ofRing t * r = ofRing b) ∧ ofRing t * r * ofRing t = ofRing t := by
  classical
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  let E : Set (Subring.center B) := {z | z * z = z ∧ ∃ r : Q, (∃ b, ofRing t * r = ofRing b) ∧
      ofRing t * r * ofRing t = ofRing (t * z)}
  have hmulc : ∀ z : Subring.center B, ofRing (t * z) = ofRing t * ofCenter z := fun z => by
    rw [map_mul, ofCenter_apply]
  have h1 : (1 : Subring.center B) ∈ E := by
    refine one_mem_of_local E (fun z hz => hz.1) ⟨by simp, 0, ⟨0, by simp⟩, by simp⟩ ?_ ?_
    · rintro z₁ ⟨h₁, r₁, ⟨b₁, hb₁⟩, hr₁⟩ z₂ ⟨h₂, r₂, ⟨b₂, hb₂⟩, hr₂⟩
      obtain ⟨hW, hZW, hJ⟩ := join_pieces h₁ h₂
      set W := z₂ * (1 - z₁) with hWdef
      have hz2W : z₂ * W = W := by rw [hWdef, ← mul_assoc, h₂]
      refine ⟨join_idem h₁ h₂, r₁ * ofCenter z₁ + r₂ * ofCenter W,
        ⟨b₁ * z₁ + b₂ * W, ?_⟩, ?_⟩
      · rw [mul_add, ← mul_assoc, ← mul_assoc, hb₁, hb₂, ofCenter_apply, ofCenter_apply,
          ← map_mul, ← map_mul, ← map_add]
      · rw [hJ, hmulc, map_add]
        calc ofRing t * (r₁ * ofCenter z₁ + r₂ * ofCenter W) * ofRing t
            = ofRing t * r₁ * (ofCenter z₁ * ofRing t) + ofRing t * r₂ * (ofCenter W * ofRing t) := by
              noncomm_ring
          _ = ofRing t * r₁ * ofRing t * ofCenter z₁ + ofRing t * r₂ * ofRing t * ofCenter W := by
              rw [ofCenter_comm, ofCenter_comm W]; noncomm_ring
          _ = ofRing t * ofCenter (z₁ * z₁) + ofRing t * ofCenter (z₂ * W) := by
              rw [hr₁, hr₂, hmulc, hmulc, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
          _ = _ := by rw [h₁, hz2W, mul_add]
    · intro 𝔪 h𝔪
      have := h𝔪.isPrime
      have := isSemisimpleRing_stalk 𝔪 hsp hfpf
      obtain ⟨-, h71, h85⟩ := stalk_ok 𝔪 hsp h47 hfpf
      have hst := stalkOre_of_P_85 𝔪 hsp hfpf h85
      set φ := (stalkπ 𝔪).comp (ofRing : B →+* Q) with hφ
      set τ : stalkA 𝔪 := ⟨φ t, t, rfl⟩ with hτ
      have hproj := h71 (Ideal.span {τ}) (Submodule.fg_span_singleton τ)
      let f : stalkA 𝔪 →ₗ[stalkA 𝔪] Ideal.span {τ} :=
        (LinearMap.toSpanSingleton _ _ τ).codRestrict _ fun c =>
          Submodule.smul_mem _ c (Submodule.mem_span_singleton_self τ)
      have hfs : Function.Surjective f := by
        rintro ⟨x, hx⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨c, rfl⟩
      obtain ⟨h, hfh⟩ := Module.projective_lifting_property f LinearMap.id hfs
      set g := h ⟨τ, Submodule.mem_span_singleton_self τ⟩ with hgdef
      have hgτ : g * τ = τ :=
        congrArg Subtype.val (LinearMap.congr_fun hfh ⟨τ, Submodule.mem_span_singleton_self τ⟩)
      have hann : ∀ a : stalkA 𝔪, a * τ = 0 → a * g = 0 := by
        intro a ha
        have : a • (⟨τ, Submodule.mem_span_singleton_self τ⟩ : Ideal.span {τ}) = 0 :=
          Subtype.ext (by simpa using ha)
        have h0 := congrArg h this
        rwa [map_smul, map_zero, smul_eq_mul] at h0
      obtain ⟨y, hy⟩ := isVonNeumannRegular_stalk 𝔪 hns (τ : _)
      obtain ⟨u, w, v, hvu, huw⟩ := left_frac 𝔪 hsp hfpf hst (1 - (τ : _) * y)
      have hwτ : (⟨φ w, w, rfl⟩ : stalkA 𝔪) * τ = 0 := Subtype.ext (by
        change stalkπ 𝔪 (ofRing w) * (τ : _) = 0
        rw [← huw, mul_assoc, sub_mul, one_mul, ← hy, sub_self, mul_zero])
      have hwg : stalkπ 𝔪 (ofRing w) * (g : _) = 0 := congrArg Subtype.val (hann _ hwτ)
      have hsg : (1 - (τ : _) * y) * (g : _) = 0 := by
        calc (1 - (τ : _) * y) * (g : _)
            = stalkπ 𝔪 (v * ofRing u) * ((1 - (τ : _) * y) * (g : _)) := by rw [hvu, one_mul]
          _ = stalkπ 𝔪 v * ((stalkπ 𝔪 (ofRing u) * (1 - (τ : _) * y)) * (g : _)) := by
              rw [map_mul]; noncomm_ring
          _ = 0 := by rw [huw, hwg, mul_zero]
      have hg : (g : _) = (τ : _) * (y * g) := by
        rw [sub_mul, one_mul, sub_eq_zero] at hsg; rw [← mul_assoc]; exact hsg
      obtain ⟨r, hr⟩ := stalkπ_surjective 𝔪 (y * g)
      obtain ⟨G, hG⟩ := g.property
      have hq1 : stalkπ 𝔪 (ofRing t * r - ofRing G) = 0 := by
        rw [map_sub, map_mul, hr]
        change (τ : _) * (y * g) - φ G = 0
        rw [hG, ← hg, sub_self]
      have hq2 : stalkπ 𝔪 (ofRing t * r * ofRing t - ofRing t) = 0 := by
        rw [map_sub, map_mul, map_mul, hr]
        change (τ : _) * (y * g) * τ - τ = 0
        rw [← hg, ← Subring.coe_mul, hgτ, sub_self]
      obtain ⟨ζ, hζ, hζm, e1, e2⟩ := kill₂ h𝔪 hq1 hq2
      rw [sub_mul, sub_eq_zero] at e1 e2
      refine ⟨ζ, ⟨hζ, r * ofCenter ζ, ⟨G * ζ, ?_⟩, ?_⟩, hζm⟩
      · rw [← mul_assoc, e1, map_mul, ofCenter_apply]
      · rw [hmulc, ← e2, mul_assoc, mul_assoc, ofCenter_comm, ← mul_assoc, ← mul_assoc]
  obtain ⟨-, r, hb, htr⟩ := h1
  refine ⟨r, hb, ?_⟩
  rw [htr, OneMemClass.coe_one, mul_one]

omit 𝔪 in
/-- **Semiprime + exchange + left FPF ⟹ left semihereditary.** -/
theorem P_71_left (hsp : P_11 B) (h47 : P_47 B) (hfpf : P_79.{u}.left B) : P_71.left B := by
  intro I hI
  obtain ⟨t, rfl⟩ := ((isBezout hsp h47 hfpf).isPrincipal_of_FG I hI).principal
  obtain ⟨r, ⟨b, hb⟩, htr⟩ := exists_reg hsp h47 hfpf t
  exact projective_span hb htr

end Global

end FPFExchBez

end DartLean
