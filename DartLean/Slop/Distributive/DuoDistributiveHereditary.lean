module

public import DartLean.Slop.Distributive.DistributiveQuasiDuo
public import DartLean.Slop.Annihilators.ReducedAnnihilator
public import DartLean.Slop.RingTheorems.T_100120
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_72.Def

/-! # Duo, distributive and (semi)hereditary rings (Tuganbaev, *Semidistributive Modules and Rings*)

Left-handed helper lemmas (Tuganbaev 7.32–7.34).  All
proofs are elementwise "localizations at a maximal left ideal `M`": for a left duo / left
distributive ring a maximal left ideal is two-sided and completely prime, and the arguments only
use elements outside `M` as local units, never an actual ring of quotients.

* `distrib_of_exists_mul_mem`: converse of Stephenson's criterion
  (`exists_mul_mem_span_of_distrib`).
* `isReduced_of_duo`: left duo + principal left ideals projective ⟹ reduced.
* `distrib_of_duo_of_projective`: **left duo + 2-generated left ideals projective ⟹ left
  distributive** (Tuganbaev 7.32(2), here without localization: with the dual basis
  `x = αx + γy`, `y = βx + δy` of `Rx + Ry`, if `(Ry : x) + (Rx : y) ⊆ M` then `α, δ ∉ M`,
  `β, γ ∈ M`, and the relation `xy ∈ Rx` forces `(wαα) x = 0` with `w = αδ - β'γ ∉ M`).
* `duo_of_distrib_of_hereditary`: **left hereditary + left distributive ⟹ left duo**
  (Tuganbaev 7.33 (⟹)): if `a r ∉ R a` locally at `M`, Stephenson makes the elements `a rⁿ`
  locally comparable; the dual basis of the projective left ideal `Σₙ R a rⁿ` stops the chain
  `R a ⊆ R a r ⊆ ⋯` locally, and cancelling `rⁿ` (the "locally zero" elements form a completely
  prime set, by the Rickart property) gives `a r ∈ R a` locally.
* `semihereditary_of_duo_of_distrib_right`: **left duo + right distributive + left Rickart ⟹
  left semihereditary** (Tuganbaev 7.34 (5)⟹(1), without flatness: a finitely generated left
  ideal `I = Σ R xᵢ` admits `Σ dᵢ = 1` with `I dᵢ ⊆ R xᵢ`, so `I` is a retract of `⊕ R xᵢ`). -/

@[expose] public section

universe u

namespace DartLean

namespace DuoDistributive

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Converse of Stephenson's criterion**: if for all `x y` there is `c` with `c y ∈ R x` and
`(1 - c) x ∈ R y`, then the lattice of left ideals is distributive. -/
theorem distrib_of_exists_mul_mem
    (h : ∀ x y : R, ∃ c : R, c * y ∈ Ideal.span ({x} : Set R) ∧
      (1 - c) * x ∈ Ideal.span ({y} : Set R)) :
    P_104.left R := by
  intro A B C
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro a ⟨ha, hbc⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hbc
  obtain ⟨d, hd1, hd2⟩ := h b c
  have hdc : d * c ∈ B := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)) hd1
  have hdb : (1 - d) * b ∈ C := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc)) hd2
  have e : b + c = d * (b + c) + (1 - d) * (b + c) := by noncomm_ring
  rw [e]
  refine Submodule.add_mem_sup ⟨A.mul_mem_left _ ha, ?_⟩ ⟨A.mul_mem_left _ ha, ?_⟩
  · rw [mul_add]; exact B.add_mem (B.mul_mem_left _ hb) hdc
  · rw [mul_add]; exact C.add_mem hdb (C.mul_mem_left _ hc)

/-- A maximal left ideal which is a two-sided ideal is completely prime. -/
theorem mem_or_mem_of_isMaximal {M : Ideal R} (hM : M.IsMaximal)
    (htwo : ∀ x ∈ M, ∀ r : R, x * r ∈ M) {a b : R} (hab : a * b ∈ M) : a ∈ M ∨ b ∈ M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have htop : M ⊔ Ideal.span {a} = ⊤ := by
    refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h => ha ?_)
    rw [h]; exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self a)
  have h1 : (1 : R) ∈ M ⊔ Ideal.span {a} := htop ▸ Submodule.mem_top
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  apply hb
  have : b = m * b + r * (a * b) := by rw [← mul_assoc, ← add_mul, hmy, one_mul]
  rw [this]
  exact M.add_mem (htwo m hm b) (M.mul_mem_left r hab)

/-- The dual basis of a projective principal left ideal `R a`: some `c` with `c a = a` whose left
annihilator contains that of `a`. -/
theorem exists_mul_eq_of_projective (a : R) [Module.Projective R (Ideal.span ({a} : Set R))] :
    ∃ c : R, c * a = a ∧ ∀ r : R, r * a = 0 → r * c = 0 := by
  set I := Ideal.span ({a} : Set R)
  have ha : a ∈ I := Ideal.mem_span_singleton_self a
  let π : R →ₗ[R] I :=
    (LinearMap.toSpanSingleton R R a).codRestrict I (fun r => by
      simpa using I.mul_mem_left r ha)
  have hπ : Function.Surjective π := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨r, Subtype.ext (by simp [π])⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨h ⟨a, ha⟩, ?_, ?_⟩
  · have := congrArg Subtype.val (LinearMap.congr_fun hh ⟨a, ha⟩)
    simpa [π] using this
  · intro r hr
    have h0 : r • (⟨a, ha⟩ : I) = 0 := Subtype.ext (by simpa using hr)
    have := congrArg h h0
    rwa [map_smul, map_zero, smul_eq_mul] at this

/-- The dual basis of a projective left ideal `R x + R y`. -/
theorem exists_dual_pair (x y : R) [Module.Projective R (Ideal.span ({x, y} : Set R))] :
    ∃ α β γ δ : R, α * x + γ * y = x ∧ β * x + δ * y = y ∧
      ∀ r s : R, r * x + s * y = 0 → r * α + s * β = 0 ∧ r * γ + s * δ = 0 := by
  set I := Ideal.span ({x, y} : Set R)
  have hx : x ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hy : y ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let φ : R × R →ₗ[R] R :=
    (LinearMap.fst R R R).smulRight x + (LinearMap.snd R R R).smulRight y
  have hφ : ∀ p : R × R, φ p = p.1 * x + p.2 * y := fun p => by simp [φ]
  let π : R × R →ₗ[R] I := φ.codRestrict I (fun p => by
    rw [hφ]; exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy))
  have hπ : Function.Surjective π := by
    rintro ⟨z, hz⟩
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hz
    exact ⟨(a, b), Subtype.ext (hφ _)⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have key : ∀ z : I, (h z).1 * x + (h z).2 * y = z := fun z => by
    have := congrArg Subtype.val (LinearMap.congr_fun hh z)
    simpa [π, hφ] using this
  refine ⟨(h ⟨x, hx⟩).1, (h ⟨y, hy⟩).1, (h ⟨x, hx⟩).2, (h ⟨y, hy⟩).2, key _, key _, ?_⟩
  intro r s hrs
  have h0 : r • (⟨x, hx⟩ : I) + s • (⟨y, hy⟩ : I) = 0 := Subtype.ext (by simpa using hrs)
  have := congrArg h h0
  rw [map_add, map_smul, map_smul, map_zero] at this
  exact ⟨by simpa using congrArg Prod.fst this, by simpa using congrArg Prod.snd this⟩

/-- In a left duo ring, `x * r ∈ R x`. -/
theorem mul_mem_span_of_duo (hduo : P_84.left R) (x r : R) :
    x * r ∈ Ideal.span ({x} : Set R) := by
  have := hduo (Ideal.span {x})
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)

/-- In a left duo ring, `x * r = r' * x` for some `r'`. -/
theorem exists_mul_eq_of_duo (hduo : P_84.left R) (x r : R) : ∃ r' : R, r' * x = x * r :=
  Ideal.mem_span_singleton'.mp (mul_mem_span_of_duo hduo x r)

/-- Idempotents of a left duo ring are central. -/
theorem idem_comm_of_duo (hduo : P_84.left R) {c : R} (hc : c * c = c) (r : R) :
    c * r = r * c := by
  obtain ⟨p, hp⟩ := exists_mul_eq_of_duo hduo c r
  obtain ⟨q, hq⟩ := exists_mul_eq_of_duo hduo (1 - c) r
  have e1 : c * r * c = c * r := by rw [← hp, mul_assoc, hc]
  have e2 : (1 - c) * r * c = 0 := by
    rw [← hq, mul_assoc, sub_mul, one_mul, hc, sub_self, mul_zero]
  have : r * c - c * r * c = 0 := by rw [← e2]; noncomm_ring
  rw [e1, sub_eq_zero] at this
  exact this.symm

/-- The Rickart idempotent: if `R a` is projective, there is an idempotent `c` with `c a = a`
whose left annihilator is that of `a`. -/
theorem exists_idem_of_projective (a : R) [Module.Projective R (Ideal.span ({a} : Set R))] :
    ∃ c : R, c * c = c ∧ c * a = a ∧ ∀ r : R, r * a = 0 → r * c = 0 := by
  obtain ⟨c, hca, hann⟩ := exists_mul_eq_of_projective a
  refine ⟨c, ?_, hca, hann⟩
  have h1 : (1 - c) * a = 0 := by rw [sub_mul, one_mul, hca, sub_self]
  have := hann _ h1
  rw [sub_mul, one_mul, sub_eq_zero] at this
  exact this.symm

/-- Idempotents central + principal left ideals projective ⟹ reduced. -/
theorem isReduced_of_central_idem (hc : ∀ c : R, c * c = c → ∀ r : R, c * r = r * c)
    (hp : ∀ a : R, Module.Projective R (Ideal.span ({a} : Set R))) : IsReduced R := by
  refine isReduced_of_sq fun a ha => ?_
  have := hp a
  obtain ⟨c, hcc, hca, hann⟩ := exists_idem_of_projective a
  rw [← hca, hc c hcc, hann a ha]

/-- **Left duo + principal left ideals projective ⟹ reduced.** -/
theorem isReduced_of_duo (hduo : P_84.left R)
    (hp : ∀ a : R, Module.Projective R (Ideal.span ({a} : Set R))) : IsReduced R :=
  isReduced_of_central_idem (fun _ hc r => idem_comm_of_duo hduo hc r) hp

/-- **Left duo + all 2-generated left ideals projective ⟹ left distributive** (Tuganbaev 7.32(2),
left-handed). -/
theorem distrib_of_duo_of_projective (hduo : P_84.left R)
    (hp : ∀ x y : R, Module.Projective R (Ideal.span ({x, y} : Set R))) :
    P_104.left R := by
  have hp1 : ∀ a : R, Module.Projective R (Ideal.span ({a} : Set R)) := fun a => by
    have := hp a a; rwa [Set.pair_eq_singleton] at this
  have := isReduced_of_duo hduo hp1
  apply distrib_of_exists_mul_mem
  intro x y
  set L1 : Ideal R := Submodule.comap (LinearMap.mulRight R x) (Ideal.span {y})
  set L2 : Ideal R := Submodule.comap (LinearMap.mulRight R y) (Ideal.span {x})
  suffices hsup : L1 ⊔ L2 = ⊤ by
    have h1 : (1 : R) ∈ L1 ⊔ L2 := hsup ▸ Submodule.mem_top
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Submodule.mem_sup.mp h1
    refine ⟨c2, hc2, ?_⟩
    have : 1 - c2 = c1 := by rw [← h12]; abel
    rw [this]; exact hc1
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have htwo : ∀ z ∈ M, ∀ r : R, z * r ∈ M := fun z hz r => by
    have := hduo M; exact Ideal.mul_mem_right r M hz
  have hprime : ∀ {a b : R}, a * b ∈ M → a ∈ M ∨ b ∈ M := fun h =>
    mem_or_mem_of_isMaximal hM htwo h
  have h1M : (1 : R) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have inL1 : ∀ c, c * x ∈ Ideal.span ({y} : Set R) → c ∈ M := fun c hc =>
    hle (Submodule.mem_sup_left hc)
  have inL2 : ∀ c, c * y ∈ Ideal.span ({x} : Set R) → c ∈ M := fun c hc =>
    hle (Submodule.mem_sup_right hc)
  obtain ⟨α, β, γ, δ, hx, hy, hrel⟩ := exists_dual_pair x y
  have e1 : (1 - α) * x = γ * y := by linear_combination (norm := noncomm_ring) -hx
  have e2 : (1 - δ) * y = β * x := by linear_combination (norm := noncomm_ring) -hy
  have hsx : ∀ c, c * x ∈ Ideal.span ({x} : Set R) := fun c =>
    Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self x)
  have hsy : ∀ c, c * y ∈ Ideal.span ({y} : Set R) := fun c =>
    Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self y)
  have hα1 : 1 - α ∈ M := inL1 _ (by rw [e1]; exact hsy γ)
  have hδ1 : 1 - δ ∈ M := inL2 _ (by rw [e2]; exact hsx β)
  have hγ : γ ∈ M := inL2 _ (by rw [← e1]; exact hsx _)
  have hα : α ∉ M := fun h => h1M (by simpa using M.add_mem hα1 h)
  have hδ : δ ∉ M := fun h => h1M (by simpa using M.add_mem hδ1 h)
  obtain ⟨u, hu⟩ := exists_mul_eq_of_duo hduo x y
  obtain ⟨x', hx'⟩ := exists_mul_eq_of_duo hduo α x
  obtain ⟨β', hβ'⟩ := exists_mul_eq_of_duo hduo α β
  have hr := hrel (-u) x (by rw [neg_mul, hu, neg_add_cancel])
  have huα : u * α = x * β := by
    have := hr.1; rw [neg_mul, neg_add_eq_zero] at this; exact this
  have huγ : u * γ = x * δ := by
    have := hr.2; rw [neg_mul, neg_add_eq_zero] at this; exact this
  -- `(x' β' - α u) α = 0`
  have k1 : (x' * β' - α * u) * α = 0 := by
    calc (x' * β' - α * u) * α = x' * (β' * α) - α * (u * α) := by noncomm_ring
      _ = (x' * α) * β - α * x * β := by rw [hβ', huα]; noncomm_ring
      _ = 0 := by rw [hx']; noncomm_ring
  have k2 : α * (x' * β' - α * u) = 0 := ReducedAnn.mul_eq_zero_symm k1
  set w := α * δ - β' * γ with hw
  have k3 : (α * x') * w = 0 := by
    calc (α * x') * w = α * (x' * α) * δ - α * x' * β' * γ := by rw [hw]; noncomm_ring
      _ = α * α * (u * γ) - α * x' * β' * γ := by rw [hx', huγ]; noncomm_ring
      _ = -(α * (x' * β' - α * u)) * γ := by noncomm_ring
      _ = 0 := by rw [k2]; noncomm_ring
  have k4 : w * (α * x') = 0 := ReducedAnn.mul_eq_zero_symm k3
  have k5 : (w * α * α) * x = 0 := by
    calc (w * α * α) * x = w * α * (x' * α) := by rw [hx']; noncomm_ring
      _ = (w * (α * x')) * α := by noncomm_ring
      _ = 0 := by rw [k4, zero_mul]
  have hM5 : w * α * α ∈ M := inL1 _ (by rw [k5]; exact Submodule.zero_mem _)
  have hwM : w ∉ M := fun h => by
    have : α * δ ∈ M := by
      have := M.add_mem h (M.mul_mem_left β' hγ); rwa [hw, sub_add_cancel] at this
    rcases hprime this with h' | h'
    · exact hα h'
    · exact hδ h'
  rcases hprime hM5 with h' | h'
  · rcases hprime h' with h'' | h''
    · exact hwM h''
    · exact hα h''
  · exact hα h'

/-- **Left hereditary + left distributive ⟹ left duo** (Tuganbaev 7.33 (⟹), left-handed).

Fix `a r` and suppose `a r ∉ R a`; then `L = {c | c a r ∈ R a}` lies in a maximal left ideal `M`,
which is two-sided (`P_96_left_of_P_104_left`) and completely prime.  Elements outside `M` act as
local units: `S = R \ M` satisfies the left Ore condition (Stephenson), the relation
`x ≼ y :⟺ s x ∈ R y` for some `s ∉ M` is a preorder in which any two elements are comparable, and
the locally zero elements `{z | t z = 0, t ∉ M}` form a completely prime set (reducedness and the
Rickart idempotents).  The dual basis of the projective left ideal `Σₙ R a rⁿ` has `a` supported
on `n ≤ N`; if no step `a rⁿ⁺¹ ≼ a rⁿ` occurred, `a ≼ a r^{N+1}` would force the coordinates of
`a r^{N+1}` beyond `N` to vanish locally, so `a r^{N+1} ≼ a r^N`.  Cancelling `rⁿ` then gives
`a r ≼ a`, i.e. `L ⊄ M`. -/
theorem duo_of_distrib_of_hereditary (hd : P_104.left R)
    (hh : ∀ I : Ideal R, Module.Projective R I) : P_84.left R := by
  have hcen : ∀ c : R, c * c = c → ∀ r : R, c * r = r * c := fun c hc r =>
    P_40_of_distrib hd c hc r
  have : IsReduced R := isReduced_of_central_idem hcen fun a => hh _
  have hsymm : ∀ {x y : R}, x * y = 0 → y * x = 0 := fun h => ReducedAnn.mul_eq_zero_symm h
  suffices key : ∀ a r : R, a * r ∈ Ideal.span ({a} : Set R) by
    intro I
    exact ⟨fun b ha => (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) (key _ b)⟩
  intro a r
  set L : Ideal R := Submodule.comap (LinearMap.mulRight R (a * r)) (Ideal.span {a})
  by_contra hnot
  have hne : L ≠ ⊤ := fun h => hnot (by
    have : (1 : R) ∈ L := h ▸ Submodule.mem_top
    simpa [L] using this)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have htwo : ∀ z ∈ M, ∀ s : R, z * s ∈ M :=
    DistributiveQuasiDuo.P_96_left_of_P_104_left hd M hM
  have hprime : ∀ {x y : R}, x * y ∈ M → x ∈ M ∨ y ∈ M := fun h =>
    mem_or_mem_of_isMaximal hM htwo h
  have h1M : (1 : R) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hnm : ∀ {x y : R}, x ∉ M → y ∉ M → x * y ∉ M := fun hx hy h => (hprime h).elim hx hy
  have h1c : ∀ {c : R}, c ∈ M → 1 - c ∉ M := fun hc h => h1M (by simpa using M.add_mem h hc)
  have inL : ∀ c, c * (a * r) ∈ Ideal.span ({a} : Set R) → c ∈ M := fun c hc => hle hc
  -- the left Ore condition for `R \ M`
  have hore : ∀ p s : R, s ∉ M → ∃ u v : R, u ∉ M ∧ u * p = v * s := by
    intro p s hs
    obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd s p
    by_cases hcM : c ∈ M
    · obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp hc2
      refine ⟨d, 1 - c, fun hdM => hnm (h1c hcM) hs ?_, hd'⟩
      rw [← hd']; exact htwo d hdM p
    · obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hc1
      exact ⟨c, v, hcM, hv.symm⟩
  -- locally zero elements, and the local divisibility preorder
  let H : R → Prop := fun z => ∃ t, t ∉ M ∧ t * z = 0
  let P : R → R → Prop := fun x y => ∃ s p : R, s ∉ M ∧ s * x = p * y
  have hHprime : ∀ x y : R, H (x * y) → H x ∨ H y := by
    rintro x y ⟨t, ht, htxy⟩
    have h1 : x * (y * t) = 0 := by
      have h2 : y * (t * x) = 0 := hsymm (by rw [mul_assoc]; exact htxy)
      exact hsymm (by rw [mul_assoc]; exact h2)
    have := hh (Ideal.span {y * t})
    obtain ⟨c, hcc, hcz, hann⟩ := exists_idem_of_projective (y * t)
    have hxc : x * c = 0 := hann x h1
    by_cases hcM : c ∈ M
    · right
      have e : (1 - c) * y * t = 0 := by rw [mul_assoc, sub_mul, one_mul, hcz, sub_self]
      refine ⟨t * (1 - c), hnm ht (h1c hcM), ?_⟩
      have := hsymm e
      simpa [mul_assoc] using this
    · left
      exact ⟨c, hcM, by rw [hcen c hcc]; exact hxc⟩
  have hHpow : ∀ n : ℕ, H (r ^ n) → H r := by
    intro n
    induction n with
    | zero =>
      rintro ⟨t, ht, h0⟩
      exfalso; apply ht
      have : t = 0 := by simpa using h0
      rw [this]; exact M.zero_mem
    | succ n ih =>
      intro hn
      rw [pow_succ] at hn
      exact (hHprime _ _ hn).elim ih id
  have Prefl : ∀ x, P x x := fun x => ⟨1, 1, h1M, rfl⟩
  have Ptrans : ∀ x y z, P x y → P y z → P x z := by
    rintro x y z ⟨s, p, hs, hsp⟩ ⟨s', p', hs', hsp'⟩
    obtain ⟨u, v, hu, huv⟩ := hore p s' hs'
    refine ⟨u * s, v * p', hnm hu hs, ?_⟩
    calc u * s * x = u * (s * x) := mul_assoc _ _ _
      _ = (u * p) * y := by rw [hsp, mul_assoc]
      _ = v * (s' * y) := by rw [huv, mul_assoc]
      _ = v * p' * z := by rw [hsp', mul_assoc]
  have Pmul : ∀ q x y, P x y → P (q * x) y := by
    rintro q x y ⟨s, p, hs, hsp⟩
    obtain ⟨u, v, hu, huv⟩ := hore q s hs
    refine ⟨u, v * p, hu, ?_⟩
    calc u * (q * x) = (u * q) * x := (mul_assoc _ _ _).symm
      _ = v * (s * x) := by rw [huv, mul_assoc]
      _ = v * p * y := by rw [hsp, mul_assoc]
  have Padd : ∀ x x' y, P x y → P x' y → P (x + x') y := by
    rintro x x' y ⟨s, p, hs, hsp⟩ ⟨s', p', hs', hsp'⟩
    obtain ⟨u, v, hu, huv⟩ := hore s s' hs'
    refine ⟨u * s, u * p + v * p', hnm hu hs, ?_⟩
    calc u * s * (x + x') = u * (s * x) + (u * s) * x' := by noncomm_ring
      _ = u * (p * y) + v * (s' * x') := by rw [hsp, huv]; noncomm_ring
      _ = (u * p + v * p') * y := by rw [hsp']; noncomm_ring
  have PH : ∀ x y, H x → P x y := by
    rintro x y ⟨t, ht, htx⟩
    exact ⟨t, 0, ht, by rw [htx, zero_mul]⟩
  have Pcomp : ∀ x y, P x y ∨ P y x := by
    intro x y
    obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd x y
    by_cases hcM : c ∈ M
    · left
      obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc2
      exact ⟨1 - c, p, h1c hcM, hp.symm⟩
    · right
      obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc1
      exact ⟨c, p, hcM, hp.symm⟩
  have hHa : ¬ H a := by
    rintro ⟨t, ht, hta⟩
    exact ht (inL t (by rw [← mul_assoc, hta, zero_mul]; exact Submodule.zero_mem _))
  have hHr : ¬ H r := by
    rintro ⟨t, ht, htr⟩
    have hrt : r * t = 0 := hsymm htr
    have hsq : (t * (a * r)) * (t * (a * r)) = 0 := by
      calc (t * (a * r)) * (t * (a * r)) = t * a * (r * t) * (a * r) := by noncomm_ring
        _ = 0 := by rw [hrt]; simp
    have h0 : t * (a * r) = 0 := IsReduced.eq_zero _ ⟨2, by rw [sq]; exact hsq⟩
    exact ht (inL t (by rw [h0]; exact Submodule.zero_mem _))
  -- the projective left ideal `Σₙ R a rⁿ`
  let z : ℕ → R := fun n => a * r ^ n
  let φ : (ℕ →₀ R) →ₗ[R] R := Finsupp.linearCombination R z
  have := hh (LinearMap.range φ)
  obtain ⟨h, hhid⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  have hrep : ∀ w : LinearMap.range φ,
      ∑ k ∈ (h w).support, h w k * z k = (w : R) := fun w => by
    have := congrArg Subtype.val (LinearMap.congr_fun hhid w)
    simpa [φ, Finsupp.linearCombination_apply, Finsupp.sum] using this
  let zI : ℕ → LinearMap.range φ := fun n => ⟨z n, ⟨Finsupp.single n 1, by simp [φ]⟩⟩
  set N := (h (zI 0)).support.sup id with hN
  have hNk : ∀ k, N < k → h (zI 0) k = 0 := by
    intro k hk
    by_contra hk0
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hk0)
    exact absurd this (not_le.mpr hk)
  have hclaim : ∃ n, P (z (n + 1)) (z n) := by
    by_contra hcon
    push Not at hcon
    have hstep : ∀ n, P (z n) (z (n + 1)) := fun n =>
      (Pcomp (z n) (z (n + 1))).resolve_right (hcon n)
    have hdown : ∀ i ≤ N, P (z (N - i)) (z N) := by
      intro i
      induction i with
      | zero => intro _; simpa using Prefl (z N)
      | succ i ih =>
        intro hi
        have h1 := hstep (N - (i + 1))
        have e : N - (i + 1) + 1 = N - i := by omega
        rw [e] at h1
        exact Ptrans _ _ _ h1 (ih (by omega))
    have hle' : ∀ k ≤ N, P (z k) (z N) := fun k hk => by
      have := hdown (N - k) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hk] at this
    obtain ⟨t, p, ht, htp⟩ := Ptrans _ _ _ (hle' 0 (Nat.zero_le _)) (hstep N)
    have hI : t • zI 0 = p • zI (N + 1) := Subtype.ext (by simpa [zI] using htp)
    have hcoef : ∀ k, N < k → p * h (zI (N + 1)) k = 0 := by
      intro k hk
      have := congrArg (fun f => f k) (congrArg h hI)
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
      rw [← this, hNk k hk, mul_zero]
    have hHp : ¬ H p := by
      rintro ⟨s, hs, hsp⟩
      apply hHa
      refine ⟨s * t, hnm hs ht, ?_⟩
      have : s * t * z 0 = 0 := by rw [mul_assoc, htp, ← mul_assoc, hsp, zero_mul]
      simpa [z] using this
    have hHc : ∀ k, N < k → H (h (zI (N + 1)) k) := fun k hk =>
      (hHprime p _ ⟨1, h1M, by rw [one_mul, hcoef k hk]⟩).resolve_left hHp
    apply hcon N
    have hsum := hrep (zI (N + 1))
    change _ = z (N + 1) at hsum
    rw [← hsum]
    refine Finset.sum_induction _ (fun x => P x (z N)) (fun x x' => Padd x x' (z N))
      ⟨1, 0, h1M, by simp⟩ fun k _ => ?_
    by_cases hk : k ≤ N
    · exact Pmul _ _ _ (hle' k hk)
    · obtain ⟨t', ht', ht'0⟩ := hHc k (not_le.mp hk)
      exact PH _ _ ⟨t', ht', by rw [← mul_assoc, ht'0, zero_mul]⟩
  obtain ⟨n, s, p, hs, hsp⟩ := hclaim
  have e : (s * a * r - p * a) * r ^ n = 0 := by
    have h' : s * (a * r ^ (n + 1)) = p * (a * r ^ n) := hsp
    rw [pow_succ'] at h'
    calc (s * a * r - p * a) * r ^ n = s * (a * (r * r ^ n)) - p * (a * r ^ n) := by
          noncomm_ring
      _ = 0 := by rw [h', sub_self]
  rcases hHprime _ _ ⟨1, h1M, by rw [one_mul, e]⟩ with ⟨t, ht, hte⟩ | hrn
  · apply hnm ht hs
    apply inL
    have h' : t * s * (a * r) = (t * p) * a := by
      rw [mul_sub, sub_eq_zero] at hte; simpa [mul_assoc] using hte
    rw [h']; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)
  · exact hHr (hHpow n hrn)

/-- Rickart: principal left ideals are projective (the argument of `T_591`). -/
theorem projective_span_singleton_of_P_72 (hr : P_72.left R) (x : R) :
    Module.Projective R (Ideal.span ({x} : Set R)) := by
  obtain ⟨p, hp⟩ := hr x
  have hrange : LinearMap.range (LinearMap.mulRight R x) = Ideal.span {x} := by
    ext y
    simp [LinearMap.mem_range, Ideal.mem_span_singleton']
  have e1 : (R ⧸ LinearMap.ker (LinearMap.mulRight R x)) ≃ₗ[R] p :=
    Submodule.quotientEquivOfIsCompl _ _ hp
  have e2 : (R ⧸ LinearMap.ker (LinearMap.mulRight R x)) ≃ₗ[R]
      LinearMap.range (LinearMap.mulRight R x) :=
    (LinearMap.mulRight R x).quotKerEquivRange
  have hpproj : Module.Projective R p :=
    Module.Projective.of_split (p.subtype) (Submodule.projectionOnto p _ hp.symm)
      (by ext y; simp [Submodule.projectionOnto_apply_left])
  have : Module.Projective R (LinearMap.range (LinearMap.mulRight R x)) :=
    Module.Projective.of_equiv (e2.symm.trans e1).symm
  rw [hrange] at this
  exact this

/-- **Partition of unity** for a finite set `S` of generators in a left duo ring satisfying the
right-handed Stephenson condition: `Σ d s = 1` with `y d s ∈ R s` for all `s, y ∈ S`. -/
theorem exists_partition (hduo : P_84.left R)
    (hst : ∀ x y : R, ∃ d : R, y * d ∈ Ideal.span ({x} : Set R) ∧
      x * (1 - d) ∈ Ideal.span ({y} : Set R))
    (S : Finset R) (hS : S.Nonempty) :
    ∃ d : R → R, ∑ s ∈ S, d s = 1 ∧ ∀ s ∈ S, ∀ y ∈ S, y * d s ∈ Ideal.span ({s} : Set R) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    intro s hs y hy
    rw [Finset.mem_singleton] at hs hy
    subst hs; subst hy
    rw [mul_one]; exact Ideal.mem_span_singleton_self _
  | cons x S hx hS ih =>
    obtain ⟨e, he1, he⟩ := ih
    choose d hd1 hd2 using hst x
    have hne : ∀ s ∈ S, s ≠ x := fun s hs h => hx (h ▸ hs)
    refine ⟨fun t => if t = x then ∑ s ∈ S, e s * d s else e t * (1 - d t), ?_, ?_⟩
    · rw [Finset.sum_cons]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun s hs => (by simp [hne s hs] :
          (if s = x then ∑ s ∈ S, e s * d s else e s * (1 - d s)) = e s * (1 - d s)),
        ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun s _ => by noncomm_ring).trans he1
    · intro t ht y hy
      rw [Finset.mem_cons] at ht hy
      rcases ht with rfl | ht
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Ideal.sum_mem _ fun s hs => ?_
        rcases hy with rfl | hy
        · exact mul_mem_span_of_duo hduo _ _
        · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (he s hs y hy)
          rw [← mul_assoc, ← hc, mul_assoc]
          exact Ideal.mul_mem_left _ _ (hd1 s)
      · have htx : t ≠ x := fun h => hx (h ▸ ht)
        simp only [htx, ↓reduceIte]
        rcases hy with rfl | hy
        · obtain ⟨c, hc⟩ := exists_mul_eq_of_duo hduo y (e t)
          rw [← mul_assoc, ← hc, mul_assoc]
          exact Ideal.mul_mem_left _ _ (hd2 t)
        · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (he t ht y hy)
          rw [← mul_assoc, ← hc, mul_assoc]
          exact Ideal.mul_mem_left _ _ (mul_mem_span_of_duo hduo t _)

/-- **Left duo + right distributive + left Rickart ⟹ left semihereditary** (Tuganbaev 7.34
(5)⟹(1), left-handed and with fewer hypotheses: only left duo, and distributivity only on the
right). -/
theorem semihereditary_of_duo_of_distrib_right (hduo : P_84.left R) (hd : P_104.right R)
    (hr : P_72.left R) : P_71.left R := by
  classical
  have hst : ∀ x y : R, ∃ d : R, y * d ∈ Ideal.span ({x} : Set R) ∧
      x * (1 - d) ∈ Ideal.span ({y} : Set R) := by
    intro x y
    obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib (R := Rᵐᵒᵖ) hd (op x) (op y)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hc1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hc2
    refine ⟨unop c, ?_, ?_⟩
    · have h' : y * unop c = x * unop a := by
        have := congrArg unop ha; simpa using this.symm
      rw [h']; exact mul_mem_span_of_duo hduo x _
    · have h' : x * (1 - unop c) = y * unop b := by
        have := congrArg unop hb; simpa using this.symm
      rw [h']; exact mul_mem_span_of_duo hduo y _
  intro I hI
  obtain ⟨S, rfl⟩ := hI
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    rw [Finset.coe_empty, Ideal.span_empty]
    exact Module.Projective.of_split (0 : (⊥ : Ideal R) →ₗ[R] R) 0
      (LinearMap.ext fun _ => Subsingleton.elim _ _)
  obtain ⟨d, hd1, hd2⟩ := exists_partition hduo hst S hS
  set I := Ideal.span (S : Set R)
  have hmem : ∀ s ∈ S, ∀ w ∈ I, w * d s ∈ Ideal.span ({s} : Set R) := by
    intro s hs w hw
    induction hw using Submodule.span_induction with
    | mem y hy => exact hd2 s hs y hy
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact Ideal.add_mem _ hu hv
    | smul c u _ hu => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hu
  have hproj : ∀ s : S, Module.Projective R (Ideal.span ({(s : R)} : Set R)) := fun s =>
    projective_span_singleton_of_P_72 hr s
  have hle : ∀ s : S, Ideal.span ({(s : R)} : Set R) ≤ I := fun s =>
    Ideal.span_mono (Set.singleton_subset_iff.mpr s.property)
  let i : I →ₗ[R] (∀ s : S, Ideal.span ({(s : R)} : Set R)) :=
    LinearMap.pi fun s => ((LinearMap.mulRight R (d s)).comp I.subtype).codRestrict _
      (fun w => by simpa using hmem s s.property w w.property)
  let j : (∀ s : S, Ideal.span ({(s : R)} : Set R)) →ₗ[R] I :=
    ∑ s : S, (Submodule.inclusion (hle s)).comp (LinearMap.proj s)
  have : Module.Projective R (∀ s : S, Ideal.span ({(s : R)} : Set R)) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R))
  refine Module.Projective.of_split i j (LinearMap.ext fun w => Subtype.ext ?_)
  simp only [i, j, LinearMap.comp_apply, LinearMap.sum_apply, Submodule.coe_sum, LinearMap.id_apply]
  simp only [Submodule.coe_inclusion, LinearMap.proj_apply, LinearMap.pi_apply,
    LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.mulRight_apply]
  rw [← Finset.mul_sum, Finset.sum_coe_sort S d, hd1, mul_one]

end DuoDistributive

end DartLean
