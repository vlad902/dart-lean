module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # FI-injective semilocal rings

Engine of `T_100628` and of semilocal ∧ FI on both sides ⟹ semiperfect.  Left-handed
throughout: `Ideal R` is the lattice of left ideals, and `P_108.left R` (FI-injectivity) extends a
left-linear map out of a left ideal with finitely generated image to a right multiplication.

* **T_100628** (`p85_left`): semilocal ∧ left FI ⟹ finite left uniform dimension.  For an
  independent family `R x₀ ⊕ R x₁ ⊕ …`, FI applied to the projection onto `R xₙ` gives `gₙ` with
  `xₘ gₙ = 0` (`m ≠ n`) and `xₙ gₙ = xₙ`; the right ideals
  `Aₙ = {r | xᵢ r ∈ xᵢ J for i < n}` then strictly decrease and contain `J`, against the right
  Artinianity of `R ⧸ J`.
* `p25`: semilocal ∧ FI on both sides ⟹ semiperfect, via semipotence and
  `idempotentsLiftModJacobson_of_isSemipotentRing`.
-/

namespace FISemilocal

/-! ## A descending-chain lemma for `R ⧸ J(R)` -/

section Chain

variable {S : Type u} [Ring S]

/-- If `S ⧸ J(S)` is left Artinian, there is no strictly descending chain of left ideals of `S`
containing `J(S)`. -/
theorem false_of_strictAnti (hart : IsArtinianRing (S ⧸ Ring.jacobson S)) (A : ℕ → Ideal S)
    (hJ : ∀ n, Ring.jacobson S ≤ A n) (hanti : ∀ n, A (n + 1) ≤ A n)
    (hstrict : ∀ n, ∃ g ∈ A n, g ∉ A (n + 1)) : False := by
  set π := Ideal.Quotient.mk (Ring.jacobson S)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  set B : ℕ → Ideal (S ⧸ Ring.jacobson S) := fun n => (A n).map π
  have hlt : ∀ n, B (n + 1) < B n := by
    intro n
    obtain ⟨g, hgA, hgA'⟩ := hstrict n
    refine lt_of_le_of_ne (Ideal.map_mono (hanti n)) fun heq => hgA' ?_
    have hg : π g ∈ B (n + 1) := by
      rw [heq]; exact Ideal.mem_map_of_mem _ hgA
    obtain ⟨y, hyA, hy⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hg
    have hsub : g - y ∈ Ring.jacobson S := by
      rw [← Ideal.Quotient.eq]; exact hy.symm
    have := (A (n + 1)).add_mem (hJ (n + 1) hsub) hyA
    rwa [sub_add_cancel] at this
  obtain ⟨M, ⟨n, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range B) ⟨B 0, 0, rfl⟩
  exact hmin _ ⟨n + 1, rfl⟩ (hlt n)

end Chain

/-! ## T_100628: semilocal ∧ left FI ⟹ finite left uniform dimension -/

section UniformDimension

variable {R : Type u} [Ring R]

/-- The right ideal `{r | xᵢ r ∈ xᵢ J(R) for all i < n}`, as a left ideal of `Rᵐᵒᵖ`. -/
def chainIdeal (x : ℕ → R) (n : ℕ) : Ideal Rᵐᵒᵖ where
  carrier := {s | ∀ i < n, ∃ j ∈ Ring.jacobson R, x i * s.unop = x i * j}
  zero_mem' i _ := ⟨0, (Ring.jacobson R).zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb i hi
    obtain ⟨j, hj, hja⟩ := ha i hi
    obtain ⟨k, hk, hkb⟩ := hb i hi
    exact ⟨j + k, (Ring.jacobson R).add_mem hj hk, by rw [unop_add, mul_add, mul_add, hja, hkb]⟩
  smul_mem' := by
    intro c a ha i hi
    obtain ⟨j, hj, hja⟩ := ha i hi
    refine ⟨j * c.unop, (Ring.jacobson R).mul_mem_right _ hj, ?_⟩
    rw [smul_eq_mul, unop_mul, ← mul_assoc, hja, mul_assoc]

/-- **T_100628, left-handed**: a semilocal left FI-injective ring has finite left uniform
dimension. -/
theorem p85_left (h24 : P_24 R) (hL : P_108.left R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  choose x hxf hx0 using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  have hg : ∀ n, ∃ g : R, (∀ m, m ≠ n → x m * g = 0) ∧ x n * g = x n := by
    intro n
    have hdisj : Disjoint (⨆ (m) (_ : m ≠ n), f m) (Ideal.span {x n}) :=
      (hind n).symm.mono_right ((Ideal.span_singleton_le_iff_mem _).mpr (hxf n))
    obtain ⟨g, hK, hLg⟩ :=
      FIInjective.exists_mul_of_disjoint hL hdisj (Submodule.fg_span_singleton _)
    refine ⟨g, fun m hmn => hK _ ?_, hLg _ (Ideal.mem_span_singleton_self _)⟩
    exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hmn (hxf m))
  choose g hg0 hg1 using hg
  have hart : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := P_24.symmetric h24
  refine false_of_strictAnti hart (chainIdeal x) ?_ ?_ ?_
  · intro n s hs i _
    exact ⟨s.unop, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hs), rfl⟩
  · intro n s hs i hi
    exact hs i (Nat.lt_succ_of_lt hi)
  · intro n
    refine ⟨op (g n), fun i hi => ⟨0, (Ring.jacobson R).zero_mem, ?_⟩, fun h => ?_⟩
    · rw [unop_op, hg0 n i (Nat.ne_of_lt hi), mul_zero]
    · obtain ⟨j, hj, hjx⟩ := h n (Nat.lt_succ_self n)
      rw [unop_op, hg1] at hjx
      obtain ⟨v, hv⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hj).exists_right_inv
      apply hx0 n
      calc x n = x n * ((1 - j) * v) := by rw [hv, mul_one]
        _ = (x n - x n * j) * v := by noncomm_ring
        _ = 0 := by rw [← hjx, sub_self, zero_mul]

end UniformDimension

/-! ## The shift construction -/

section Shift

variable {S : Type u} [Ring S]

/-- **The shift construction** (mirrored).  In a left
FI-injective ring, let `R b ∩ l(a) = 0` with `b ≠ 0`, and `K ⊇ l(a)` a left ideal maximal with
`K ∩ R b = 0`.  FI applied to the projection `K ⊕ R b → R b` gives `c` with `K c = 0`, `b c = b`;
then `c ∈ a S`, `l(c) = l(c²) = K` (maximality), `c² - c ∈ Z_l = J`, and `R c²` is essential in
`R c` (because `K ∩ R c = 0` and `R b ⊆ R c²`). -/
theorem exists_shift (hL : P_108.left S) {a b : S} (hdisj : ∀ y : S, y * b * a = 0 → y * b = 0) :
    ∃ c : S, (∃ s, c = a * s) ∧ c * c - c ∈ Ring.jacobson S ∧ b * c = b ∧
      (∀ y, y * c * c = 0 → y * c = 0) ∧
      (∀ y, y * c ≠ 0 → ∃ t r : S, t * y * c ≠ 0 ∧ t * y * c = r * c * c) := by
  have hpi := T_160 hL
  set L : Ideal S := Ideal.span {b} with hLdef
  have hdisj0 : Disjoint L (leftAnnihilator {a}) := by
    rw [Submodule.disjoint_def]
    intro z hzL hza
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hzL
    exact hdisj y (mem_leftAnnihilator_singleton.mp hza)
  obtain ⟨K, hlK, hmax⟩ := exists_maximal_disjoint_of_le hdisj0
  have hess : IsEssential (L ⊔ K) := isEssential_sup_of_maximal_disjoint hmax
  obtain ⟨c, hcK, hcL⟩ :=
    FIInjective.exists_mul_of_disjoint hL hmax.1.symm (Submodule.fg_span_singleton b)
  have hbc : b * c = b := hcL b (Ideal.mem_span_singleton_self b)
  have hLc : ∀ z ∈ L, z * c = z := hcL
  obtain ⟨s, hs⟩ := (P_95_iff S).mp hpi a c fun x hx => hcK x (hlK
    (mem_leftAnnihilator_singleton.mpr hx))
  -- `l(c²) ≤ K` by maximality of `K`.
  have hlc2 : ∀ y, y * c * c = 0 → y ∈ K := by
    intro y hy
    have hdisj2 : Disjoint L (leftAnnihilator {c * c}) := by
      rw [Submodule.disjoint_def]
      intro z hzL hz
      have h1 := mem_leftAnnihilator_singleton.mp hz
      rw [← mul_assoc, hLc z hzL, hLc z hzL] at h1
      exact h1
    have hle : K ≤ leftAnnihilator {c * c} := fun k hk =>
      mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, hcK k hk, zero_mul])
    exact hmax.2 hdisj2 hle (mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, hy]))
  refine ⟨c, ⟨s, hs⟩, ?_, hbc, fun y hy => hcK y (hlc2 y hy), ?_⟩
  · apply mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi
    refine IsEssential.mono (fun t ht => ?_) hess
    obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp ht
    rw [mem_leftAnnihilator_singleton, mul_sub, add_mul, add_mul, ← mul_assoc, ← mul_assoc,
      hLc l hl, hLc l hl, hcK k hk, zero_mul]
    abel
  · intro y hy
    have hne : (Ideal.span {y * c} : Ideal S) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hy
    obtain ⟨z, ⟨hzLK, hzy⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hne)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hzy
    obtain ⟨l, hl, k, hk, hlk⟩ := Submodule.mem_sup.mp hzLK
    -- `k = (t y - r) c` lies in `K ∩ R c = 0`
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    have hk' : k = (t * y - r * b) * c := by
      rw [sub_mul, mul_assoc r, hbc, mul_assoc t, ← hlk]; abel
    have hk0 : k = 0 := by
      rw [hk'] at hk ⊢
      exact hcK _ (hlc2 _ (by rw [hcK _ hk]))
    refine ⟨t, r * b, by rwa [← mul_assoc] at hz0, ?_⟩
    rw [mul_assoc t, ← hlk, hk0, add_zero, mul_assoc r, hbc, mul_assoc r, hbc]

/-- **The shift of an element outside `J`.**  For `a ∉ J(S)` in a left FI-injective ring there
is `c ∈ a S` with `c̄` a nonzero idempotent of `S ⧸ J`, `l(c) = l(c²)`, and `R c²` essential in
`R c`. -/
theorem exists_shift_of_not_mem (hL : P_108.left S) {a : S} (ha : a ∉ Ring.jacobson S) :
    ∃ c : S, (∃ s, c = a * s) ∧ c * c - c ∈ Ring.jacobson S ∧ c ∉ Ring.jacobson S ∧
      (∀ y, y * c * c = 0 → y * c = 0) ∧
      (∀ y, y * c ≠ 0 → ∃ t r : S, t * y * c ≠ 0 ∧ t * y * c = r * c * c) := by
  have hpi := T_160 hL
  have hness : ¬ IsEssential (leftAnnihilator {a}) := fun h =>
    ha (mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi h)
  simp only [IsEssential, not_forall] at hness
  obtain ⟨K, hK, hKa⟩ := hness
  rw [not_not] at hKa
  obtain ⟨b, hbK, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hdisj : ∀ y : S, y * b * a = 0 → y * b = 0 := by
    intro y hy
    have hmem : y * b ∈ leftAnnihilator {a} ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hy, K.smul_mem y hbK⟩
    rw [hKa] at hmem
    simpa using hmem
  obtain ⟨c, hcs, hcc, hbc, h1, h2⟩ := exists_shift hL hdisj
  refine ⟨c, hcs, hcc, fun hc => hb0 ?_, h1, h2⟩
  obtain ⟨v, hv⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hc).exists_right_inv
  calc b = b * ((1 - c) * v) := by rw [hv, mul_one]
    _ = (b - b * c) * v := by noncomm_ring
    _ = 0 := by rw [hbc, sub_self, zero_mul]

end Shift

/-! ## Making a shift group-invertible (mirrored) -/

section LemmaB

variable {R : Type u} [Ring R]

/-- Making a shift group-invertible (mirrored).  Let `R` be FI-injective on both sides.  Let `c`
satisfy `l(c) = l(c²)` with `R c²` essential in `R c`, and let `d ∈ R c` satisfy
`r(d) = r(d²)` and `c d - c ∈ J`.  Then also `l(d) = l(d²)`, so `d = u d² = d² v`, and
`g = u d = d v` is an idempotent with `g - d ∈ J` whenever `d² - d ∈ J`. -/
theorem exists_idem (hL : P_108.left R) (hR : P_108.right R) {c d : R}
    (hc1 : ∀ y, y * c * c = 0 → y * c = 0)
    (hc2 : ∀ y, y * c ≠ 0 → ∃ t r : R, t * y * c ≠ 0 ∧ t * y * c = r * c * c)
    (hdc : ∃ s, d = s * c) (hd : ∀ y, d * d * y = 0 → d * y = 0)
    (hcd : c * d - c ∈ Ring.jacobson R) (hdd : d * d - d ∈ Ring.jacobson R) :
    ∃ g : R, IsIdempotentElem g ∧ g - d ∈ Ring.jacobson R := by
  have hpi := T_160 hL
  have hpi' := T_160 hR
  have hess := isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective hpi hcd
  -- `ρ_{cd}` is injective on `R c`
  have step2 : ∀ y, y * c * (c * d) = 0 → y * c = 0 := by
    intro y hy
    by_contra hne
    have hspan : (Ideal.span {y * c} : Ideal R) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hne
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hspan)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
    have e1 : t * (y * c) * (c * d - c) = 0 := mem_leftAnnihilator_singleton.mp hz1
    have e2 : t * y * c * c = 0 := by
      have h0 : t * (y * c) * (c * d) = 0 := by rw [mul_assoc, hy, mul_zero]
      rw [mul_sub, h0, zero_sub, neg_eq_zero] at e1
      rw [← e1]; noncomm_ring
    exact hz0 (by rw [← mul_assoc]; exact hc1 _ e2)
  -- `ρ_d` is injective on `R c²`
  have step3 : ∀ y, y * c * c * d = 0 → y * c = 0 := fun y hy =>
    step2 y (by rw [← mul_assoc]; exact hy)
  -- `l(d) ∩ R d = 0`, using that `R c²` is essential in `R c`
  have step4 : ∀ y, y * d * d = 0 → y * d = 0 := by
    intro y hy
    obtain ⟨s, hs⟩ := hdc
    by_contra hne
    obtain ⟨t, r, ht0, htr⟩ := hc2 (y * s) (by rw [mul_assoc, ← hs]; exact hne)
    have hr : r * c * c * d = 0 := by
      rw [← htr, show t * (y * s) * c * d = t * (y * (s * c) * d) by noncomm_ring, ← hs, hy,
        mul_zero]
    apply ht0
    rw [htr, step3 r hr, zero_mul]
  -- `d = d² v` (left P-injectivity) and `d = u d²` (right P-injectivity)
  obtain ⟨v, hv⟩ := (P_95_iff R).mp hpi (d * d) d fun x hx =>
    step4 x (by rw [← mul_assoc] at hx; exact hx)
  obtain ⟨u', hu'⟩ := (P_95_iff Rᵐᵒᵖ).mp hpi' (op (d * d)) (op d) fun x hx => by
    have h1 : d * d * x.unop = 0 := by
      have := congrArg unop hx
      simpa using this
    have h2 := hd _ h1
    apply unop_injective
    simpa using h2
  have hu : d = u'.unop * (d * d) := by
    have := congrArg unop hu'
    simpa using this
  set u := u'.unop
  have hg : u * d = d * v := by
    calc u * d = u * (d * d * v) := by rw [← hv]
      _ = u * (d * d) * v := by noncomm_ring
      _ = d * v := by rw [← hu]
  refine ⟨u * d, ?_, ?_⟩
  · change u * d * (u * d) = u * d
    calc u * d * (u * d) = u * (d * (u * d)) := by noncomm_ring
      _ = u * (d * (d * v)) := by rw [hg]
      _ = u * (d * d) * v := by noncomm_ring
      _ = u * d := by rw [← hu, hg]
  · have : u * d - d = -(u * (d * d - d)) := by
      conv_lhs => rw [show u * d - d = u * d - u * (d * d) by rw [← hu]]
      noncomm_ring
    rw [this]
    exact (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left _ hdd)

end LemmaB

/-! ## Semipotence and semiperfectness -/

section Semiperfect

variable {R : Type u} [Ring R]

/-- **Lifting through a corner unit.**  If `g` is idempotent, `a ∈ R g`, `b ∈ g R` and
`b a ≡ g (mod J)`, then `h = a (1 - g + b a)⁻¹ g b` is an idempotent with `h ∈ R b` and
`h ≡ a b (mod J)`. -/
theorem exists_idem_of_corner {g a b : R} (hg : IsIdempotentElem g) (hag : a * g = a)
    (hgb : g * b = b) (hba : b * a - g ∈ Ring.jacobson R) :
    ∃ h : R, IsIdempotentElem h ∧ (∃ t, h = t * b) ∧ h - a * b ∈ Ring.jacobson R := by
  set q := b * a with hqdef
  have hgq : g * q = q := by rw [hqdef, ← mul_assoc, hgb]
  have hU : IsUnit (1 - g + q) := by
    have := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).neg_mem hba)
    rwa [show 1 - -(b * a - g) = 1 - g + q by rw [hqdef]; abel] at this
  set U := hU.unit
  have hUg : (U : R) * g = q := by
    change (1 - g + q) * g = q
    rw [add_mul, sub_mul, one_mul, hg.eq, sub_self, zero_add, hqdef, mul_assoc, hag]
  set w := ((U⁻¹ : Rˣ) : R) * g with hwdef
  have hwq : w * q = g := by
    rw [hwdef, mul_assoc, hgq, ← hUg, ← mul_assoc, Units.inv_mul, one_mul]
  have hag' : a * w * q = a := by rw [mul_assoc, hwq, hag]
  refine ⟨a * w * b, ?_, ⟨a * w, rfl⟩, ?_⟩
  · change a * w * b * (a * w * b) = a * w * b
    rw [show a * w * b * (a * w * b) = a * w * (b * a) * w * b by noncomm_ring, ← hqdef,
      hag']
  · -- `π U = 1`, so `π w = π g`, and `π (a w b) = π a π g π b = π (a b)`
    have hπU : Ideal.Quotient.mk (Ring.jacobson R) (U : R) = 1 := by
      change Ideal.Quotient.mk _ (1 - g + q) = 1
      rw [map_add, map_sub, map_one, sub_add, sub_eq_self, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem,
        show g - q = -(b * a - g) by rw [hqdef]; abel]
      exact (Ring.jacobson R).neg_mem hba
    have hπUinv : Ideal.Quotient.mk (Ring.jacobson R) ((U⁻¹ : Rˣ) : R) = 1 := by
      have h1 := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) (Units.inv_mul U)
      rwa [map_mul, hπU, mul_one, map_one] at h1
    rw [← Ideal.Quotient.eq, map_mul, map_mul, hwdef, map_mul, hπUinv, one_mul, map_mul,
      ← map_mul, hag]


/-- **Semipotence from minimal idempotents mod `J`.**  Let `R` be FI-injective on both sides and
suppose every `x ∉ J` has a left multiple `a = s x` such that `ā` is a nonzero idempotent of
`R ⧸ J` and `R̄ ā` is a minimal left ideal (every `ȳ ∈ R̄ ā`, `ȳ ≠ 0`, satisfies `R̄ ȳ ∋ ā`).
Then `R` is semipotent.  `isSemipotentRing` (semilocal) and `FISocle.isSemipotentRing` (essential
socle, T_100749) supply such an `a`. -/
theorem isSemipotentRing_of_minimal (hL : P_108.left R) (hR : P_108.right R)
    (hmin₀ : ∀ x : R, x ∉ Ring.jacobson R → ∃ a : R, (∃ s, a = s * x) ∧
      a * a - a ∈ Ring.jacobson R ∧ a ∉ Ring.jacobson R ∧
      ∀ y : R, y * a - y ∈ Ring.jacobson R → y ∉ Ring.jacobson R →
        ∃ z : R, z * y - a ∈ Ring.jacobson R) :
    IsSemipotentRing R := by
  intro x hx
  set J := Ring.jacobson R with hJdef
  set π : R →+* R ⧸ J := Ideal.Quotient.mk J with hπdef
  have hπ0 : ∀ z, π z = 0 ↔ z ∈ J := fun z => Ideal.Quotient.eq_zero_iff_mem
  have hπeq : ∀ y z, π y = π z ↔ y - z ∈ J := fun y z => Ideal.Quotient.eq
  have hπidem : ∀ z, z * z - z ∈ J → π z * π z = π z := fun z hz => by
    rw [← map_mul, hπeq]; exact hz
  obtain ⟨a, ⟨s, hadef⟩, haa, ha, hmina⟩ := hmin₀ x hx
  set e := π a with hπa
  have he : IsIdempotentElem e := hπidem a haa
  have hmin : ∀ y : R, π y * e = π y → π y ≠ 0 → ∃ z : R, π z * π y = e := by
    intro y hy hy0
    obtain ⟨z, hz⟩ := hmina y (by rw [← hπeq, map_mul]; exact hy) (by rwa [Ne, hπ0] at hy0)
    exact ⟨z, by rw [← map_mul, hπa, hπeq]; exact hz⟩
  -- the shift `c ∈ a R`
  obtain ⟨c, ⟨s₁, hcs⟩, hcc, hcJ, hc1, hc2⟩ := FISemilocal.exists_shift_of_not_mem hL ha
  have hπc := hπidem c hcc
  have hπc0 : π c ≠ 0 := by rw [Ne, hπ0]; exact hcJ
  have hac : e * π c = π c := by rw [hcs, map_mul, ← hπa, ← mul_assoc, he.eq]
  -- the mirror shift `d ∈ R c`
  have hcJ' : op c ∉ Ring.jacobson Rᵐᵒᵖ := fun h =>
    hcJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp h)
  obtain ⟨d', ⟨s₂, hds⟩, hdd, hdJ, hd1, -⟩ := FISemilocal.exists_shift_of_not_mem hR hcJ'
  set d := d'.unop with hddef
  have hd_eq : d = s₂.unop * c := by rw [hddef, hds, unop_mul, unop_op]
  have hddJ : d * d - d ∈ J := by
    rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    convert hdd using 1
    rw [hddef]; simp
  have hdJ' : d ∉ J := fun h =>
    hdJ (by rw [show d' = op d by rw [hddef, op_unop]]
            exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr h)
  have hd1' : ∀ y, d * d * y = 0 → d * y = 0 := by
    intro y hy
    have h1 : op y * d' * d' = 0 := by
      apply unop_injective
      rw [unop_mul, unop_mul, unop_op, ← hddef, ← mul_assoc, hy, unop_zero]
    have h2 := congrArg unop (hd1 (op y) h1)
    rwa [unop_mul, unop_op, ← hddef, unop_zero] at h2
  have hπd := hπidem d hddJ
  have hπd0 : π d ≠ 0 := by rw [Ne, hπ0]; exact hdJ'
  have hdc : π d * π c = π d := by rw [hd_eq, map_mul, mul_assoc, hπc]
  -- minimality: `c̄ d̄ = c̄`
  have hda0 : π d * e ≠ 0 := by
    intro h; apply hπd0; rw [← hdc, ← hac, ← mul_assoc, h, zero_mul]
  obtain ⟨z, hz⟩ := hmin (d * a) (by rw [map_mul, ← hπa, mul_assoc, he.eq])
    (by rw [map_mul, ← hπa]; exact hda0)
  rw [map_mul, ← hπa] at hz
  have hcd : π c * π d = π c := by
    have h1 : π c = π z * π d := by
      calc π c = e * π c := hac.symm
        _ = π z * (π d * e) * π c := by rw [hz]
        _ = π z * (π d * (e * π c)) := by noncomm_ring
        _ = π z * π d := by rw [hac, hdc]
    rw [h1, mul_assoc, hπd]
  have hcdJ : c * d - c ∈ J := by rw [← hπeq, map_mul]; exact hcd
  -- `exists_idem`: an idempotent `g` with `ḡ = d̄`
  obtain ⟨g, hg, hgd⟩ :=
    FISemilocal.exists_idem hL hR hc1 hc2 ⟨s₂.unop, hd_eq⟩ hd1' hcdJ hddJ
  have hπg : π g = π d := (hπeq g d).mpr hgd
  -- the corner-unit lift
  obtain ⟨h, hh, ⟨t, ht⟩, hhab⟩ := FISemilocal.exists_idem_of_corner (a := c * g)
    (b := g * d * a) hg (by rw [mul_assoc, hg.eq]) (by simp only [← mul_assoc, hg.eq])
    (by
      rw [← hπeq]; simp only [map_mul]; rw [hπg, ← hπa]
      calc π d * π d * e * (π c * π d) = π d * π d * (e * π c) * π d := by noncomm_ring
        _ = π d := by rw [hac, hπd, hdc, hπd])
  refine ⟨h, hh, Ideal.mem_span_singleton'.mpr ⟨t * g * d * s, ?_⟩, ?_⟩
  · rw [ht, hadef]; noncomm_ring
  · rintro rfl
    have h0 : π (c * g * (g * d * a)) = 0 := by
      rw [← (hπeq 0 _).mpr (by simpa using hhab), map_zero]
    simp only [map_mul] at h0; rw [hπg, ← hπa, hπd] at h0
    apply hπc0
    calc π c = π c * π d * π d * (e * π c) := by rw [hac, hcd, hcd, hπc]
      _ = π c * π d * (π d * e) * π c := by noncomm_ring
      _ = 0 := by rw [h0, zero_mul]

/-- **Semilocal ∧ FI-injective on both sides ⟹ semipotent.**  For `x ∉ J`, pick a minimal left
ideal `R̄ e ⊆ R̄ x̄` of the semisimple ring `R̄ = R ⧸ J` and a lift `a = s x` of `e`; then
`isSemipotentRing_of_minimal`. -/
theorem isSemipotentRing (h24 : P_24 R) (hL : P_108.left R) (hR : P_108.right R) :
    IsSemipotentRing R := by
  refine isSemipotentRing_of_minimal hL hR fun x hx => ?_
  set J := Ring.jacobson R with hJdef
  set π : R →+* R ⧸ J := Ideal.Quotient.mk J with hπdef
  have hπ0 : ∀ z, π z = 0 ↔ z ∈ J := fun z => Ideal.Quotient.eq_zero_iff_mem
  have hπeq : ∀ y z, π y = π z ↔ y - z ∈ J := fun y z => Ideal.Quotient.eq
  have hπidem : ∀ z, z * z - z ∈ J → π z * π z = π z := fun z hz => by
    rw [← map_mul, hπeq]; exact hz
  have : IsArtinianRing (R ⧸ J) := h24
  have : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  -- a minimal left ideal `R̄ e ⊆ R̄ x̄`
  have hne : (Ideal.span {π x} : Ideal (R ⧸ J)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, hπ0]; exact hx
  obtain ⟨A, hA, hAle⟩ := (eq_bot_or_exists_atom_le _).resolve_left hne
  obtain ⟨A', hAA'⟩ := exists_isCompl A
  obtain ⟨e, he, hAe⟩ := exists_isIdempotentElem_span_eq_of_isCompl hAA'
  have heA : e ∈ A := hAe ▸ Ideal.mem_span_singleton_self e
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hA.1 (by rw [hAe, Ideal.span_singleton_eq_bot])
  obtain ⟨σ, hσ⟩ := Ideal.mem_span_singleton'.mp (hAle heA)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective σ
  set a := s * x with hadef
  have hπa : π a = e := by rw [hadef, map_mul]; exact hσ
  clear_value a
  have hmin : ∀ y : R, π y * e = π y → π y ≠ 0 → ∃ z : R, π z * π y = e := by
    intro y hy hy0
    have hle : (Ideal.span {π y} : Ideal (R ⧸ J)) ≤ A := by
      rw [hAe, Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton'.mpr ⟨π y, hy⟩
    have hne' : (Ideal.span {π y} : Ideal (R ⧸ J)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hy0
    have heq := (hA.le_iff.mp hle).resolve_left hne'
    obtain ⟨z', hz'⟩ := Ideal.mem_span_singleton'.mp (heq ▸ heA : e ∈ Ideal.span {π y})
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
    exact ⟨z, hz'⟩
  have ha : a ∉ J := by rw [← hπ0, hπa]; exact he0
  refine ⟨a, ⟨s, hadef⟩, by rw [← hπeq, map_mul, hπa, he.eq], ha, fun y hy hy0 => ?_⟩
  obtain ⟨z, hz⟩ := hmin y (by rw [← hπa, ← map_mul, hπeq]; exact hy) (by rw [Ne, hπ0]; exact hy0)
  exact ⟨z, by rw [← hπeq, map_mul, hz, hπa]⟩

/-- A semilocal ring that is FI-injective on both sides is semiperfect. -/
theorem p25 (h24 : P_24 R) (hL : P_108.left R) (hR : P_108.right R) : P_25 R := by
  have hlift := idempotentsLiftModJacobson_of_isSemipotentRing (isSemipotentRing h24 hL hR) h24
  exact ⟨h24, P25.liftRad_iff.mpr fun x hx => by
    obtain ⟨e, he, hex⟩ := hlift x hx
    exact ⟨e, he.eq, hex⟩⟩

end Semiperfect

end FISemilocal

end DartLean
