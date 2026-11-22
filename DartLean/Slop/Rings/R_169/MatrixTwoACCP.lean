module

public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

/-! # ACC on principal left ideals of `M₂(C)` via `2`-generated submodules of `C²`

For a commutative ring `C`, the left ideal `M₂(C)·a` consists of the matrices whose rows lie in
the row span of `a`, so left ACCP of `M₂(C)` follows from ACC on `2`-generated submodules of `C²`
(`R_169.P_88_left_of_twoAcc`).

`R_169.twoAcc_of_retract` transfers that ACC along a ring map `φ : C → E` that has an
`φ(C)`-linear retraction `E → φ(C)` (e.g. a degree-`0` projection of a graded ring) and whose
kernel is Noetherian.
-/

namespace DartLean

namespace R_169

variable {C : Type*} [CommRing C]

/-- `C²` has ACC on `2`-generated submodules. -/
def TwoAcc (C : Type*) [CommRing C] : Prop :=
  ∀ v w : ℕ → (Fin 2 → C), (Monotone fun k => Submodule.span C {v k, w k}) →
    ∃ k₀, ∀ k, k₀ ≤ k → Submodule.span C {v k, w k} = Submodule.span C {v k₀, w k₀}

/-! ### Morita translation -/

/-- `M₂(C)·a ≤ M₂(C)·b` iff every row of `a` is a combination of the rows of `b`. -/
theorem span_le_span_iff (a b : Matrix (Fin 2) (Fin 2) C) :
    Ideal.span {a} ≤ Ideal.span {b} ↔
      Submodule.span C {a 0, a 1} ≤ Submodule.span C {b 0, b 1} := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton', Submodule.span_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · rintro ⟨r, rfl⟩
    have h : ∀ i, (r * b) i = r i 0 • b 0 + r i 1 • b 1 := by
      intro i; ext j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨h 0 ▸ Submodule.mem_span_pair.2 ⟨_, _, rfl⟩,
      h 1 ▸ Submodule.mem_span_pair.2 ⟨_, _, rfl⟩⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 h0
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 h1
    refine ⟨!![p, q; r, s], ?_⟩
    ext i j
    fin_cases i
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ← hpq]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ← hrs]

/-- **Left ACCP of `M₂(C)` from ACC on `2`-generated submodules of `C²`.** -/
theorem P_88_left_of_twoAcc (h : TwoAcc C) : P_88.left (Matrix (Fin 2) (Fin 2) C) := by
  change WellFoundedGT {I : Ideal (Matrix (Fin 2) (Fin 2) C) // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro I
  have hgen : ∀ k, Ideal.span {(I k).property.generator} = (I k).val :=
    fun k => (I k).property.span_singleton_generator
  set a : ℕ → Matrix (Fin 2) (Fin 2) C := fun k => (I k).property.generator with ha
  have hmono : Monotone fun k => Submodule.span C {a k 0, a k 1} := by
    intro i j hij
    rw [← span_le_span_iff, hgen, hgen]
    exact I.monotone' hij
  obtain ⟨k₀, hk₀⟩ := h (fun k => a k 0) (fun k => a k 1) hmono
  refine ⟨k₀, fun k hk => Subtype.ext ?_⟩
  refine (hgen k₀).symm.trans (Eq.trans ?_ (hgen k))
  exact le_antisymm ((span_le_span_iff _ _).2 (hk₀ k hk).ge)
    ((span_le_span_iff _ _).2 (hk₀ k hk).le)

/-! ### Transfer along a ring map with a linear retraction -/

/-- **Transfer of `TwoAcc`.**  Let `φ : C → E` be a ring map and `π : E → E` additive with
`π (φ c * e) = φ c * π e`, `π 1 = 1` and values in `φ(C)`.  If `E²` has ACC on `2`-generated
submodules and the vectors killed by `φ` lie in a Noetherian submodule `W` of `C²`, then `C²`
has ACC on `2`-generated submodules. -/
theorem twoAcc_of_retract {E : Type*} [CommRing E] (φ : C →+* E) (π : E →+ E)
    (hπ : ∀ e, ∃ c, π e = φ c) (hπmul : ∀ c e, π (φ c * e) = φ c * π e) (hπ1 : π 1 = 1)
    (hE : TwoAcc E) (W : Submodule C (Fin 2 → C)) [IsNoetherian C W]
    (hW : ∀ x : Fin 2 → C, (∀ i, φ (x i) = 0) → x ∈ W) : TwoAcc C := by
  intro v w hmono
  let φ2 : (Fin 2 → C) → (Fin 2 → E) := fun x i => φ (x i)
  have hφ2 : ∀ (a b : C) (x y : Fin 2 → C), φ2 (a • x + b • y) = φ a • φ2 x + φ b • φ2 y := by
    intro a b x y; ext i; simp [φ2]
  have hπφ : ∀ c, π (φ c) = φ c := fun c => by simpa [hπ1] using hπmul c 1
  -- pulling back membership
  have hpull : ∀ (x v w : Fin 2 → C), φ2 x ∈ Submodule.span E {φ2 v, φ2 w} →
      ∃ y ∈ Submodule.span C {v, w}, φ2 y = φ2 x := by
    intro x v w hx
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    obtain ⟨a', ha'⟩ := hπ a
    obtain ⟨b', hb'⟩ := hπ b
    refine ⟨a' • v + b' • w, Submodule.mem_span_pair.2 ⟨a', b', rfl⟩, ?_⟩
    ext i
    have := congrArg (fun z => π (z i)) hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, φ2] at this
    rw [mul_comm a, mul_comm b, hπmul, hπmul, ha', hb', hπφ] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ2, map_add, map_mul] at this ⊢
    rw [← this]; ring
  -- the image chain
  have hmonoE : Monotone fun k => Submodule.span E {φ2 (v k), φ2 (w k)} := by
    intro i j hij
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1
      (hmono hij (Submodule.subset_span (Set.mem_insert _ _)))
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1
      (hmono hij (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    rw [← hab, ← hcd, hφ2, hφ2]
    exact ⟨Submodule.mem_span_pair.2 ⟨_, _, rfl⟩, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩⟩
  obtain ⟨k₁, hk₁⟩ := hE _ _ hmonoE
  -- the kernel chain
  let K : ℕ →o Submodule C W :=
    ⟨fun k => (Submodule.span C {v k, w k}).comap W.subtype,
      fun i j hij => Submodule.comap_mono (hmono hij)⟩
  obtain ⟨k₂, hk₂⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  refine ⟨max k₁ k₂, fun k hk => le_antisymm (fun x hx => ?_) (hmono hk)⟩
  have hx' : φ2 x ∈ Submodule.span E {φ2 (v (max k₁ k₂)), φ2 (w (max k₁ k₂))} := by
    rw [hk₁ _ (le_max_left _ _), ← hk₁ k ((le_max_left _ _).trans hk)]
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
    rw [hφ2]
    exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hpull _ _ _ hx'
  have hd : x - y ∈ W := hW _ fun i => by
    have := congrFun hyx i
    simp only [φ2] at this
    simp [this]
  have hdK : (⟨x - y, hd⟩ : W) ∈ K k := by
    change x - y ∈ Submodule.span C {v k, w k}
    exact sub_mem hx (hmono hk hy)
  have hstab : K k = K (max k₁ k₂) :=
    (hk₂ k ((le_max_right _ _).trans hk)).symm.trans (hk₂ _ (le_max_right _ _))
  rw [hstab] at hdK
  have : x - y ∈ Submodule.span C {v (max k₁ k₂), w (max k₁ k₂)} := hdK
  simpa using add_mem this hy

end R_169

end DartLean
