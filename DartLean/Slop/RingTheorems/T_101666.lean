module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.RingProperties.P_86.Def
public import Mathlib.Basic.Countable.Basic
public import DartLean.Slop.FPF.FPFUniformComponents
public import DartLean.Slop.Injectivity.FaithPage
public import DartLean.RingProperties.P_149.Def

@[expose] public section

/-! # Countable left FPF rings are left Goldie

Right multipliers distinguishing every subset of an independent family bound bimodule
dimension. Uniform two-sided components transfer essentiality to the left, and a countable
graph construction gives each such component a uniform left ideal. The Faticoni embedding
theorem then bounds the number of maps out of each left ideal, ruling out strict chains of
left annihilators.

Faticoni, *Localization in finite-dimensional FPF rings* (1988), Theorem 2.6, supplies the
embedding step. No published source for the exact rule is known.
-/

/-! ## Countable ideal maps and ascending annihilator chains -/

namespace DartLean.FPFFiniteComponents

open Finset

universe u

variable {R : Type u} [Ring R]

private theorem exists_coefficients (hf : P_79.left R) (hd : P_85.left R)
    {I : Ideal R} (f : I →ₗ[R] R) : ∃ c d : R, Function.Injective (· * c) ∧
      ∀ a : I, f a * c = (a : R) * d := by
  obtain ⟨M, _, _, j, x, hfin, hj, hjess, hx⟩ := FPFDeltaStar.exists_pushout I f
  let : Module.Finite R M := hfin
  obtain ⟨θ, hθ⟩ := FPFDeltaStar.faticoni hf hd hj hjess
  have he (r : R) : θ (j r) = r * θ (j 1) := by
    conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, smul_eq_mul]
  refine ⟨θ (j 1), θ x, ?_, ?_⟩
  · intro a b hab
    apply hj
    apply hθ
    rw [he a, he b]
    exact hab
  · intro a
    rw [← he, hx _ a.property, map_smul, smul_eq_mul]

private theorem countable_ideal_hom [Countable R] (hf : P_79.left R) (hd : P_85.left R)
    (I : Ideal R) : Countable (I →ₗ[R] R) := by
  classical
  choose c d hc hcd using fun f : I →ₗ[R] R => exists_coefficients hf hd f
  refine Function.Injective.countable (f := fun f => (c f, d f)) fun f g h => ?_
  have h₁ : c f = c g := congrArg Prod.fst h
  have h₂ : d f = d g := congrArg Prod.snd h
  ext a
  apply hc f
  change f a * c f = g a * c f
  rw [hcd f, h₂, ← hcd g, h₁]

section Chain

variable (f : ℕ → Ideal R) (hmono : Monotone f)
variable (x : ℕ → R) (hx : ∀ i, ∀ a ∈ f i, a * x i = 0)

include hmono hx in
open Classical in
private theorem local_sum_eq {a : R} {n m : ℕ} (ha : a ∈ f n) (hnm : n ≤ m)
    (S : Set ℕ) :
    (∑ i ∈ range m, if i ∈ S then a * x i else 0) =
      ∑ i ∈ range n, if i ∈ S then a * x i else 0 := by
  classical
  symm
  apply sum_subset (range_mono hnm)
  intro i hi hin
  have hni : n ≤ i := by simpa using hin
  simp [hx i a (hmono hni ha)]

private noncomputable def encodedMap (S : Set ℕ) : (↥(⨆ i, f i) : Type u) →ₗ[R] R := by
  classical
  have hex (a : ↥(⨆ i, f i)) : ∃ n, (a : R) ∈ f n :=
    (Submodule.mem_iSup_of_directed f hmono.directed_le).mp a.property
  let F (a : ↥(⨆ i, f i)) := ∑ i ∈ range (hex a).choose, if i ∈ S then (a : R) * x i else 0
  have hF (a : ↥(⨆ i, f i)) (n : ℕ) (ha : (a : R) ∈ f n) :
      F a = ∑ i ∈ range n, if i ∈ S then (a : R) * x i else 0 := by
    unfold F
    exact (local_sum_eq f hmono x hx (hex a).choose_spec
      (le_max_left (hex a).choose n) S).symm.trans
      (local_sum_eq f hmono x hx ha (le_max_right (hex a).choose n) S)
  refine ⟨⟨F, ?_⟩, ?_⟩
  · intro a b
    obtain ⟨i, hi⟩ := hex a
    obtain ⟨j, hj⟩ := hex b
    have ha := hmono (le_max_left i j) hi
    have hb := hmono (le_max_right i j) hj
    simp only [hF a _ ha, hF b _ hb, hF (a+b) _ (add_mem ha hb), Submodule.coe_add, add_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    split_ifs <;> simp
  · intro r a
    obtain ⟨n, hn⟩ := hex a
    simp only [RingHom.id_apply, hF a _ hn, hF (r • a) _ (Submodule.smul_mem _ r hn),
      Submodule.coe_smul, smul_eq_mul, mul_sum, mul_assoc]
    apply sum_congr rfl
    intro k hk
    split_ifs <;> simp

open Classical in
private theorem encodedMap_apply (S : Set ℕ) (a : ↥(⨆ i, f i)) (n : ℕ) (ha : (a : R) ∈ f n) :
    encodedMap f hmono x hx S a = ∑ i ∈ range n, if i ∈ S then (a : R) * x i else 0 := by
  classical
  unfold encodedMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  generalize_proofs hp
  exact (local_sum_eq f hmono x hx hp.choose_spec (le_max_left hp.choose n) S).symm.trans
    (local_sum_eq f hmono x hx ha (le_max_right hp.choose n) S)

end Chain

/-- Countability together with finite left Goldie dimension forces the left annihilator ACC
in a left FPF ring. -/
theorem acc_of_countable [Countable R] (hf : P_79.left R) (hd : P_85.left R) :
    WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} := by
  classical
  apply wellFoundedGT_of_forall_not_strictMono
  intro F hF
  let f : ℕ → Ideal R := fun n => (F n).val
  have hm : Monotone f := hF.monotone
  have hh (n : ℕ) : ∃ x : R, (∀ a ∈ f n, a * x = 0) ∧ ∃ a ∈ f (n + 1), a * x ≠ 0 := by
    have hlt : f n < f (n + 1) := hF (Nat.lt_succ_self n)
    obtain ⟨a, ha, han⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨X, hX⟩ := (F n).property
    change f n = leftAnnihilator X at hX
    rw [hX, mem_leftAnnihilator] at han
    push Not at han
    obtain ⟨x, hx, hax⟩ := han
    exact ⟨x, fun b hb => (hX ▸ hb) x hx, a, ha, hax⟩
  choose x hx y hy hyx using hh
  have hi : Function.Injective (encodedMap f hm x hx) := by
    intro S T hST
    ext n
    by_contra hn
    have hex : ∃ k : ℕ, ¬ (k ∈ S ↔ k ∈ T) := ⟨n, hn⟩
    let k := Nat.find hex
    have hk : ¬ (k ∈ S ↔ k ∈ T) := Nat.find_spec hex
    have hprev : ∀ i < k, i ∈ S ↔ i ∈ T := fun i hi => not_not.mp (Nat.find_min hex hi)
    let a : ↥(⨆ i, f i) := ⟨y k, Submodule.mem_iSup_of_mem (k + 1) (hy k)⟩
    have h := DFunLike.congr_fun hST a
    rw [encodedMap_apply f hm x hx S a (k+1) (hy k),
      encodedMap_apply f hm x hx T a (k+1) (hy k), sum_range_succ, sum_range_succ] at h
    have hs : (∑ i ∈ range k, if i ∈ S then (a : R) * x i else 0) =
        ∑ i ∈ range k, if i ∈ T then (a : R) * x i else 0 := by
      exact sum_congr rfl fun i hi => if_congr (hprev i (mem_range.mp hi)) rfl rfl
    rw [hs, add_right_inj] at h
    by_cases hS : k ∈ S <;> by_cases hT : k ∈ T
    · exact hk (iff_of_true hS hT)
    · exact hyx k (by simpa [hS, hT, a] using h)
    · exact hyx k (by simpa [hS, hT, a] using h.symm)
    · exact hk (iff_of_false hS hT)
  have := countable_ideal_hom hf hd (⨆ i, f i)
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (↥(⨆ i, f i) →ₗ[R] R)
  exact Function.cantor_injective _ (hg.comp hi)

end DartLean.FPFFiniteComponents

/-! ## Countable graph construction in a uniform-free FPF component -/

namespace DartLean.FPFFiniteComponents

open FPFSocle

universe u

variable {R : Type u} [Ring R]

private abbrev first : (R × R) →ₗ[R] R := LinearMap.fst R R R

private def kernelCoeff (A : Ideal R) (a : R) : Ideal R :=
  A ⊓ leftAnnihilator {a}

private def singularCoeffs (A : Ideal R) (hA : RightClosed A) : Ideal R where
  carrier := {a | IsEssentialIn (kernelCoeff A a) A}
  zero_mem' := by simpa [kernelCoeff] using isEssentialIn_self A
  add_mem' := by
    intro a b ha hb
    change IsEssentialIn (kernelCoeff A a) A at ha
    change IsEssentialIn (kernelCoeff A b) A at hb
    refine ((ha.inf_of_le hb.le).trans hb).mono_left (fun x hx => ?_) inf_le_left
    change x ∈ kernelCoeff A b ⊓ kernelCoeff A a at hx
    refine ⟨hx.1.1, mem_leftAnnihilator_singleton.mpr ?_⟩
    rw [mul_add, mem_leftAnnihilator_singleton.mp hx.1.2,
      mem_leftAnnihilator_singleton.mp hx.2.2, zero_add]
  smul_mem' := by
    intro c b hb
    change IsEssentialIn (kernelCoeff A b) A at hb
    refine ⟨inf_le_left, fun K hK hK0 hdis => ?_⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    by_cases hxc : x * c = 0
    · have hmem : x ∈ kernelCoeff A (c • b) ⊓ K :=
        ⟨⟨hK hx, mem_leftAnnihilator_singleton.mpr (by rw [smul_eq_mul, ← mul_assoc, hxc, zero_mul])⟩, hx⟩
      rw [hdis] at hmem
      exact hx0 hmem
    · obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn hb (hA _ (hK hx) _) hxc
      have hmem : r*x ∈ kernelCoeff A (c • b) ⊓ K := by
        refine ⟨⟨A.mul_mem_left _ (hK hx), mem_leftAnnihilator_singleton.mpr ?_⟩, K.smul_mem r hx⟩
        simpa only [smul_eq_mul, mul_assoc] using mem_leftAnnihilator_singleton.mp hr.2
      rw [hdis] at hmem
      have hrx : r*x = 0 := hmem
      exact hr0 (by rw [smul_eq_mul, ← mul_assoc, hrx, zero_mul])

private def buffered (G : Submodule R (R × R)) (K : Ideal R) : Ideal R :=
  (G ⊓ Submodule.prod K K).map first

private structure Stage (A : Ideal R) where
  graph : Submodule R (R × R)
  vertical : ∀ y, (0, y) ∈ graph → y = 0
  bounded : graph.map first ≤ A
  space : ¬ IsEssentialIn (graph.map first) A
  essential : ∀ K : Ideal R, K ≤ A → RightClosed K → K ≠ ⊥ →
    IsEssentialIn (buffered graph K) (graph.map first)

private def Fits (G : Submodule R (R × R)) (a b : R) : Prop :=
  ∀ z ∈ G, z.1 * a + z.2 * b = 0

private theorem extend_stage {A W U V : Ideal R} (he : ∀ K : Ideal R, K ≤ A → RightClosed K → K ≠ ⊥ → IsEssentialIn K A)
    (st : Stage A) (hWA : W ≤ A)
    (hUW : U ≤ W) (hVW : V ≤ W) (hd : Disjoint (st.graph.map first) W)
    (hUV : Disjoint U V) (hV0 : V ≠ ⊥) (c : R) :
    ∃ st' : Stage A, st.graph ≤ st'.graph ∧ ∀ x ∈ U, (x, x*c) ∈ st'.graph := by
  let f : R →ₗ[R] (R × R) := (LinearMap.id : R →ₗ[R] R).prod (LinearMap.toSpanSingleton R R c)
  let G := st.graph ⊔ Submodule.map f U
  have hmap : (Submodule.map f U).map first = U := by
    rw [← Submodule.map_comp]
    have he : first ∘ₗ f = LinearMap.id := by rfl
    rw [he, Submodule.map_id]
  have hdom : G.map first = st.graph.map first ⊔ U := by
    dsimp only [G]
    rw [Submodule.map_sup, hmap]
  have hDU := hd.mono_right hUW
  have hrs : Disjoint (st.graph.map first ⊔ U) V :=
    hUV.disjoint_sup_left_of_disjoint_sup_right (hd.mono_right (sup_le hUW hVW))
  refine ⟨⟨G, ?_, ?_, ?_, ?_⟩, le_sup_left, ?_⟩
  · intro y hy
    obtain ⟨z, hz, _, ⟨x, hx, rfl⟩, h⟩ := Submodule.mem_sup.mp hy
    have hxz : z.1 + x = 0 := congrArg Prod.fst h
    have hx0 : x = 0 := hDU.le_bot
      ⟨by rw [eq_neg_of_add_eq_zero_right hxz]; exact neg_mem (Submodule.mem_map_of_mem hz), hx⟩
    have h1 : z.1 = 0 := by simpa [hx0] using hxz
    have h2 : z.2 = 0 := st.vertical _ (by simpa only [← h1] using hz)
    have hh := congrArg Prod.snd h
    simpa [f, hx0, h2] using hh.symm
  · rw [hdom]
    exact sup_le st.bounded (hUW.trans hWA)
  · intro he
    exact he.2 V (hVW.trans hWA) hV0 (by rw [hdom]; exact hrs.eq_bot)
  · intro K hKA hK hK0
    rw [hdom]
    have hb := st.essential K hKA hK hK0
    have hKU : IsEssentialIn (K ⊓ U) U := by
      rw [inf_comm]
      apply IsEssentialIn.inf_of_le _ (hUW.trans hWA)
      exact he K hKA hK hK0
    refine (hb.sup_disjoint hKU hDU).mono_left (sup_le ?_ ?_) ?_
    · exact Submodule.map_mono (inf_le_inf le_sup_left le_rfl)
    · intro x hx
      exact ⟨f x, ⟨Submodule.mem_sup_right (Submodule.mem_map_of_mem hx.2), hx.1,
        hK _ hx.1 c⟩, rfl⟩
    · rw [← hdom]
      exact Submodule.map_mono inf_le_left
  · intro x hx
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)

private theorem exists_disjoint_of_not_essential {U A : Ideal R} (hUA : U ≤ A)
    (h : ¬ IsEssentialIn U A) : ∃ W : Ideal R, W ≤ A ∧ W ≠ ⊥ ∧ Disjoint U W := by
  simp only [IsEssentialIn, hUA, true_and] at h
  push Not at h
  obtain ⟨W, hWA, hW0, hUW⟩ := h
  exact ⟨W, hWA, hW0, disjoint_iff.mpr hUW⟩

private theorem split_if_not_uniform {W : Ideal R} (hW0 : W ≠ ⊥)
    (hW : ¬ IsUniformSubmodule W) :
    ∃ U V : Ideal R, U ≤ W ∧ V ≤ W ∧ U ≠ ⊥ ∧ V ≠ ⊥ ∧ Disjoint U V := by
  rw [IsUniformSubmodule, and_iff_right hW0] at hW
  push Not at hW
  obtain ⟨U, V, hU, hV, hU0, hV0, hUV⟩ := hW
  exact ⟨U, V, hU, hV, hU0, hV0, disjoint_iff.mpr hUV⟩

private def killedComponent (A : Ideal R) (b : R) : Ideal R where
  carrier := {x | x ∈ A ∧ ∀ r : R, x * r * b = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, fun r => by rw [add_mul, add_mul, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun r x hx => ⟨A.smul_mem r hx.1, fun c => by simp [smul_eq_mul, mul_assoc, hx.2]⟩

private theorem rightClosed_killed {A : Ideal R} (hA : RightClosed A) (b : R) :
    RightClosed (killedComponent A b) :=
  fun x hx r => ⟨hA _ hx.1 _, fun s => by rw [mul_assoc x r s]; exact hx.2 _⟩

private theorem extend_to_exclude {A : Ideal R} (hA : RightClosed A)
    (he : ∀ K : Ideal R, K ≤ A → RightClosed K → K ≠ ⊥ → IsEssentialIn K A)
    (hu : ∀ U : Ideal R, U ≤ A → ¬ IsUniformSubmodule U) (st : Stage A) (a b : R) :
    ∃ st' : Stage A, st.graph ≤ st'.graph ∧
      (Fits st'.graph a b → a ∈ singularCoeffs A hA ∧ b ∈ singularCoeffs A hA) := by
  classical
  by_cases hab : a ∈ singularCoeffs A hA ∧ b ∈ singularCoeffs A hA
  · exact ⟨st, le_rfl, fun _ => hab⟩
  by_cases hfit : Fits st.graph a b
  swap
  · exact ⟨st, le_rfl, fun h => False.elim (hfit h)⟩
  let K := killedComponent A b
  by_cases hK : K = ⊥
  · obtain ⟨W, hWA, hW0, hd⟩ := exists_disjoint_of_not_essential st.bounded st.space
    obtain ⟨U, V, hUW, hVW, hU0, hV0, hUV⟩ := split_if_not_uniform hW0 (hu _ hWA)
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    have hxK : x ∉ K := by simpa [hK] using hx0
    change ¬ (x ∈ A ∧ ∀ r, x * r * b = 0) at hxK
    simp only [hWA (hUW hxU), true_and] at hxK
    push Not at hxK
    obtain ⟨c, hc⟩ := hxK
    let d := if x*a = 0 then c else 0
    obtain ⟨st', hl, hs⟩ := extend_stage he st hWA hUW hVW hd hUV hV0 d
    refine ⟨st', hl, fun hh => ?_⟩
    specialize hh (x, x*d) (hs x hxU)
    change x * a + (x*d) * b = 0 at hh
    by_cases hxa : x*a = 0
    · simp [d, hxa, hc] at hh
    · simp [d, hxa] at hh
  · have hKA : K ≤ A := fun _ h => h.1
    have hrc := rightClosed_killed hA b
    have hb : b ∈ singularCoeffs A hA := by
      apply (he K hKA hrc hK).mono_left _ inf_le_left
      intro x hx
      exact ⟨hx.1, mem_leftAnnihilator_singleton.mpr (by simpa using hx.2 1)⟩
    have ha : ¬ IsEssentialIn (kernelCoeff A a) A := fun hh => hab ⟨hh, hb⟩
    obtain ⟨W, hWA, hW0, hd⟩ := exists_disjoint_of_not_essential inf_le_left ha
    have heG := st.essential K hKA hrc hK
    have Hle : buffered st.graph K ≤ kernelCoeff A a := by
      rintro x ⟨z, hz, rfl⟩
      have hzK : z.2 ∈ K := hz.2.2
      have hzb : z.2 * b = 0 := by simpa using hzK.2 1
      exact ⟨hKA hz.2.1, mem_leftAnnihilator_singleton.mpr (by simpa [hzb] using hfit z hz.1)⟩
    have hDW : Disjoint (st.graph.map first) W := by
      by_contra hn
      have hDW0 : st.graph.map first ⊓ W ≠ ⊥ := fun h => hn (disjoint_iff.mpr h)
      have := heG.2 _ inf_le_left hDW0
      apply this
      apply le_bot_iff.mp
      intro x hx
      exact (hd.mono_left Hle).le_bot ⟨hx.1, hx.2.2⟩
    obtain ⟨U, V, hUW, hVW, hU0, hV0, hUV⟩ := split_if_not_uniform hW0 (hu _ hWA)
    obtain ⟨st', hl, hs⟩ := extend_stage he st hWA hUW hVW hDW hUV hV0 0
    refine ⟨st', hl, fun hh => False.elim ?_⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    specialize hh (x, x*0) (hs x hx)
    have hxa : x*a = 0 := by simpa using hh
    exact hx0 (hd.le_bot ⟨⟨hWA (hUW hx), mem_leftAnnihilator_singleton.mpr hxa⟩, hUW hx⟩)

/-- Countability excludes uniform-free nonzero two-sided components whose nonzero
two-sided subideals are left essential. -/
theorem exists_uniform_left [Countable R] (hf : P_79.left R) {A : Ideal R} (hA : RightClosed A)
    (hA0 : A ≠ ⊥)
    (he : ∀ K : Ideal R, K ≤ A → RightClosed K → K ≠ ⊥ → IsEssentialIn K A) :
    ∃ U : Ideal R, U ≤ A ∧ IsUniformSubmodule U := by
  classical
  by_contra hu
  push Not at hu
  have bad : ∀ st : Stage A, ∀ a b : R, ∃ st' : Stage A, st.graph ≤ st'.graph ∧
      (Fits st'.graph a b → a ∈ singularCoeffs A hA ∧ b ∈ singularCoeffs A hA) :=
    fun st a b => extend_to_exclude hA he hu st a b
  choose next hnext using bad
  let init : Stage A := ⟨⊥, fun y hy => congrArg Prod.snd ((Submodule.mem_bot R).mp hy),
    by simp, by simpa only [Submodule.map_bot] using fun h => hA0 (eq_bot_of_isEssentialIn_bot h), fun K _ _ _ => by
      simpa [buffered] using isEssentialIn_self (⊥ : Ideal R)⟩
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (R × R)
  let enum := Function.invFun enc
  have hen : Function.LeftInverse enum enc := Function.leftInverse_invFun henc
  let st : ℕ → Stage A := fun n => Nat.rec init (fun i s => next s (enum i).1 (enum i).2) n
  let G : Submodule R (R × R) := ⨆ n, (st n).graph
  have hmono : Monotone fun n => (st n).graph :=
    monotone_nat_of_le_succ fun n => (hnext (st n) (enum n).1 (enum n).2).1
  have hvert : ∀ y, (0, y) ∈ G → y = 0 := by
    intro y hy
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hy
    exact (st n).vertical y hn
  have hbad {a b : R} (hfit : Fits G a b) :
      a ∈ singularCoeffs A hA ∧ b ∈ singularCoeffs A hA := by
    have h := (hnext (st (enc (a,b))) (enum (enc (a,b))).1 (enum (enc (a,b))).2).2
    simpa only [hen (a,b)] using h (fun z hz => by
      rw [hen (a,b)]
      exact hfit z (le_iSup (fun n => (st n).graph) (enc (a,b)+1) hz))
  have hfaith : FaithfulSMul R ((R × R) ⧸ G) := by
    refine ⟨fun {a b} h => sub_eq_zero.mp (hvert _ ?_)⟩
    have hh := h (G.mkQ (0, 1))
    rw [← sub_eq_zero, ← sub_smul, ← map_smul] at hh
    exact (Submodule.Quotient.mk_eq_zero G).mp (by simpa [Prod.smul_mk, smul_eq_mul] using hh)
  obtain ⟨n, g, v, hsum⟩ := FaithPage.exists_trace_eq_one (hf _ inferInstance hfaith)
  have hg (i : Fin n) : ∀ v, g i v ∈ singularCoeffs A hA := by
    intro v
    let h := g i ∘ₗ G.mkQ
    let a := h (1, 0)
    let b := h (0, 1)
    have hh (z : R × R) : h z = z.1 * a + z.2 * b := by
      have hz : z = z.1 • ((1 : R), (0 : R)) + z.2 • ((0 : R), (1 : R)) := by ext <;> simp
      conv_lhs => rw [hz, map_add, map_smul, map_smul]
      rfl
    have hf' : Fits G a b := fun z hz => by
      rw [← hh]
      change g i (G.mkQ z) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero G).mpr hz, map_zero]
    obtain ⟨ha, hb⟩ := hbad hf'
    obtain ⟨z, rfl⟩ := G.mkQ_surjective v
    change h z ∈ singularCoeffs A hA
    rw [hh]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  have h1 : (1 : R) ∈ singularCoeffs A hA := hsum ▸ Submodule.sum_mem _ (fun i _ => hg i (v i))
  have hz : kernelCoeff A (1 : R) = ⊥ := by
    ext x
    change (x ∈ A ∧ x ∈ leftAnnihilator {(1 : R)}) ↔ x = 0
    rw [mem_leftAnnihilator_singleton, mul_one]
    exact ⟨And.right, fun hx => ⟨hx.symm ▸ zero_mem A, hx⟩⟩
  have hh : IsEssentialIn (kernelCoeff A (1 : R)) A := h1
  rw [hz] at hh
  exact hA0 (eq_bot_of_isEssentialIn_bot hh)

end DartLean.FPFFiniteComponents

namespace DartLean

open FPFSocle FPFFiniteComponents

universe u

variable {R : Type u} [Ring R]

private theorem no_bimodule_indep [Countable R] (hf : P_79.left R) {I : ℕ → Ideal R}
    (hr : ∀ i, RightClosed (I i)) (h0 : ∀ i, I i ≠ ⊥) (hi : iSupIndep I) : False := by
  choose b hb using exists_proj hf hr hi
  have hb' : Function.Injective b := by
    intro S T h
    ext i
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h0 i)
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
    · simp [hS, hT]
    · exfalso
      exact hx0 (by rw [← (hb S i x hx).1 hS, h, (hb T i x hx).2 hT])
    · exfalso
      exact hx0 (by rw [← (hb T i x hx).1 hT, ← h, (hb S i x hx).2 hS])
    · simp [hS, hT]
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat R
  exact Function.cantor_injective _ (hg.comp hb')

private theorem rightClosed_sup {A B : Ideal R} (ha : RightClosed A) (hb : RightClosed B) :
    RightClosed (A ⊔ B) :=
  fun x hx r => by
    obtain ⟨a, hA, b, hB, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (ha _ hA _))
      (Submodule.mem_sup_right (hb _ hB _))

private theorem exists_uniform_bimodule [Countable R] (hf : P_79.left R) {I : Ideal R}
    (hI : RightClosed I) (hI0 : I ≠ ⊥) :
    ∃ A : Ideal R, A ≤ I ∧ RightClosed A ∧ A ≠ ⊥ ∧
      ∀ K L : Ideal R, K ≤ A → L ≤ A → RightClosed K → RightClosed L →
        K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥ := by
  classical
  by_contra hn
  push Not at hn
  have split (A : Ideal R) : ∃ K L : Ideal R, (A ≤ I → RightClosed A → A ≠ ⊥ →
      K ≤ A ∧ L ≤ A ∧ RightClosed K ∧ RightClosed L ∧ K ≠ ⊥ ∧ L ≠ ⊥ ∧ Disjoint K L) := by
    by_cases hA : A ≤ I ∧ RightClosed A ∧ A ≠ ⊥
    · obtain ⟨K, L, hK, hL, hrK, hrL, hK0, hL0, hd⟩ := hn A hA.1 hA.2.1 hA.2.2
      exact ⟨K, L, fun _ _ _ => ⟨hK, hL, hrK, hrL, hK0, hL0, disjoint_iff.mpr hd⟩⟩
    · exact ⟨⊥, ⊥, fun h1 h2 h3 => (hA ⟨h1,h2,h3⟩).elim⟩
  choose K L hs using split
  let A : ℕ → Ideal R := fun n => K^[n] I
  let B : ℕ → Ideal R := fun n => L (A n)
  have hAs (n : ℕ) : A (n+1) = K (A n) := Function.iterate_succ_apply' K n I
  have ha (n : ℕ) : A n ≤ I ∧ RightClosed (A n) ∧ A n ≠ ⊥ := by
    induction n with
    | zero => exact ⟨le_rfl, hI, hI0⟩
    | succ n ih =>
      have h := hs (A n) ih.1 ih.2.1 ih.2.2
      rw [hAs]
      exact ⟨h.1.trans ih.1, h.2.2.1, h.2.2.2.2.1⟩
  have step (n : ℕ) := hs (A n) (ha n).1 (ha n).2.1 (ha n).2.2
  have hd (n : ℕ) : Disjoint (A n) ((Finset.range n).sup B) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, hAs]
      exact (step n).2.2.2.2.2.2.disjoint_sup_right_of_disjoint_sup_left
        (ih.mono_left (sup_le (step n).1 (step n).2.1))
  exact no_bimodule_indep hf (fun n => (step n).2.2.2.1)
    (fun n => (step n).2.2.2.2.2.1)
    (iSupIndep_nat_of_disjoint_sup_range B (fun n => (hd n).mono_left (step n).2.1))

private theorem exists_maximal_disjoint_rightClosed (K : Ideal R) :
    ∃ B : Ideal R, Maximal (fun B => RightClosed B ∧ Disjoint K B) B := by
  have hex : ∃ B : Ideal R,
      Maximal (fun B => RightClosed B ∧ Disjoint K B) B := by
    refine zorn_le₀ {B : Ideal R | RightClosed B ∧ Disjoint K B} (fun ch hch hchain => ?_)
    refine ⟨sSup ch, ⟨?_, ?_⟩, fun C hC => le_sSup hC⟩
    · by_cases hne : ch.Nonempty
      · intro x hx a
        obtain ⟨C, hC, hxC⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hx
        exact le_sSup hC ((hch hC).1 _ hxC _)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
        simp [RightClosed]
    · by_cases hne : ch.Nonempty
      · rw [disjoint_iff_inf_le]
        intro x hx
        obtain ⟨C, hC, hxC⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hx.2
        exact (hch hC).2.le_bot ⟨hx.1, hxC⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
        exact disjoint_bot_right
  obtain ⟨B, hB⟩ := hex
  exact ⟨B, hB⟩

private theorem left_essential_in_uniform_bimodule (hf : P_79.left R) {A K : Ideal R}
    (hA : RightClosed A) (hKA : K ≤ A) (hK : RightClosed K) (_hK0 : K ≠ ⊥)
    (hm : ∀ L : Ideal R, L ≤ A → RightClosed L → L ≠ ⊥ → K ⊓ L ≠ ⊥) :
    IsEssentialIn K A := by
  obtain ⟨B, hB⟩ := exists_maximal_disjoint_rightClosed K
  have hd : Disjoint B A := by
    rw [disjoint_iff, inf_comm]
    by_contra hn
    have hh := hm (A ⊓ B) inf_le_left (fun x hx r => ⟨hA _ hx.1 _, hB.1.1 _ hx.2 _⟩) hn
    exact hh (disjoint_iff.mp (hB.1.2.mono_right inf_le_right))
  apply isEssentialIn_of_disjoint_of_isEssential_sup _ hKA hd
  apply essential_of_bimodule_essential hf (rightClosed_sup hK hB.1.1)
  intro L hL hL0 hdis
  have hBL : Disjoint B L := (disjoint_iff.mpr hdis).mono_left le_sup_right
  have hKL : Disjoint K (B ⊔ L) := hB.1.2.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.mpr hdis)
  have hlB := (hB.2 ⟨rightClosed_sup hB.1.1 hL, hKL⟩ le_sup_left).trans' (le_sup_right : L ≤ B ⊔ L)
  exact hL0 (le_bot_iff.mp (fun x hx => hBL.le_bot ⟨hlB hx, hx⟩))

private theorem exists_finite_component [Countable R] (hf : P_79.left R) {I : Ideal R}
    (hI : RightClosed I) (hI0 : I ≠ ⊥) :
    ∃ A : Ideal R, A ≤ I ∧ RightClosed A ∧ A ≠ ⊥ ∧ HasFiniteUniformDimension R A := by
  obtain ⟨A, hAI, hA, hA0, hm⟩ := exists_uniform_bimodule hf hI hI0
  have he (K : Ideal R) (hKA : K ≤ A) (hK : RightClosed K) (hK0 : K ≠ ⊥) :=
    left_essential_in_uniform_bimodule hf hA hKA hK hK0 (fun L hLA hL hL0 =>
      hm _ _ hKA hLA hK hL hK0 hL0)
  obtain ⟨U, hUA, hU⟩ := exists_uniform_left hf hA hA0 he
  refine ⟨A, hAI, hA, hA0, finite_dim_component hf hA hU ?_⟩
  exact fun K hKA hK hK0 => by rw [inf_comm]; exact (he K hKA hK hK0).2 U hUA hU.ne_bot

private theorem finite_dim_sup {A B : Ideal R} (hA : HasFiniteUniformDimension R A)
    (hB : HasFiniteUniformDimension R B) (hd : Disjoint A B) :
    HasFiniteUniformDimension R (↥(A ⊔ B)) := by
  let f : (A × B) →ₗ[R] ↥(A ⊔ B) :=
    (A.subtype.coprod B.subtype).codRestrict _ (fun x => Submodule.mem_sup.mpr
      ⟨x.1, x.1.property, x.2, x.2.property, rfl⟩)
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he : (x.1 : R) + x.2 = 0 := congrArg Subtype.val hx
    have hx1 : (x.1 : R) = 0 :=
      hd.le_bot ⟨x.1.property, by rw [eq_neg_of_add_eq_zero_left he]; exact B.neg_mem x.2.property⟩
    have hx2 : (x.2 : R) = 0 := by simpa [hx1] using he
    exact Prod.ext (Subtype.ext hx1) (Subtype.ext hx2)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp x.property
    exact ⟨(⟨a,ha⟩, ⟨b,hb⟩), Subtype.ext he⟩
  exact hasFiniteUniformDimension_congr (LinearEquiv.ofBijective f ⟨hi,hs⟩)
    (hasFiniteUniformDimension_prod hA hB)

private theorem finite_dim_of_countable [Countable R] (hf : P_79.left R) : P_85.left R := by
  classical
  have ex : ∃ A : Ideal R, RightClosed A ∧ HasFiniteUniformDimension R A ∧
      ∀ K : Ideal R, RightClosed K → K ≠ ⊥ → A ⊓ K ≠ ⊥ := by
    by_contra hn
    push Not at hn
    have step (A : Ideal R) : ∃ B : Ideal R,
        (RightClosed A → HasFiniteUniformDimension R A →
          RightClosed B ∧ B ≠ ⊥ ∧ HasFiniteUniformDimension R B ∧ Disjoint A B) := by
      by_cases hA : RightClosed A ∧ HasFiniteUniformDimension R A
      · obtain ⟨K, hK, hK0, hd⟩ := hn A hA.1 hA.2
        obtain ⟨B, hBK, hB, hB0, hdim⟩ := exists_finite_component hf hK hK0
        exact ⟨B, fun _ _ => ⟨hB, hB0, hdim, (disjoint_iff.mpr hd).mono_right hBK⟩⟩
      · exact ⟨⊥, fun h1 h2 => (hA ⟨h1,h2⟩).elim⟩
    choose B hs using step
    let A : ℕ → Submodule R R := fun n => Nat.rec (motive := fun _ => Submodule R R) ⊥ (fun _ J => J ⊔ B J) n
    have hAs (n : ℕ) : A (n+1) = A n ⊔ B (A n) := rfl
    have ha (n : ℕ) : RightClosed (A n) ∧ HasFiniteUniformDimension R (↥(A n) : Type u) := by
      induction n with
      | zero =>
        change RightClosed (⊥ : Ideal R) ∧ HasFiniteUniformDimension R ↥(⊥ : Ideal R)
        exact ⟨by simp [RightClosed], hasFiniteUniformDimension_of_subsingleton⟩
      | succ n ih =>
        rw [hAs]
        have h := hs (A n) ih.1 ih.2
        exact ⟨rightClosed_sup ih.1 h.1, finite_dim_sup ih.2 h.2.2.1 h.2.2.2⟩
    have heq (n : ℕ) : (Finset.range n).sup (fun k => B (A k)) = A n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Finset.range_add_one, Finset.sup_insert, ih, hAs, sup_comm]
    have hstep (n : ℕ) := hs (A n) (ha n).1 (ha n).2
    exact no_bimodule_indep hf (fun n => (hstep n).1) (fun n => (hstep n).2.1)
      (iSupIndep_nat_of_disjoint_sup_range (fun n => B (A n)) (fun n => by
        rw [heq]; exact (hstep n).2.2.2.symm))
  obtain ⟨A, hA, hdim, he⟩ := ex
  exact FPFDeltaStar.hasFiniteUniformDimension_of_isEssential hdim A.subtype_injective
    (by simpa using essential_of_bimodule_essential hf hA he)

/-- A countable left FPF ring is left Goldie. -/
@[dart_ring_theorem]
theorem T_101666 : P_149 R ∧ P_79.left R → P_86.left R := by
  rintro ⟨hc, hf⟩
  let : Countable R := hc
  have hdim := finite_dim_of_countable hf
  exact ⟨hdim, acc_of_countable hf hdim⟩

theorem T_101666_mirror : P_149 R ∧ P_79.right R → P_86.right R :=
  fun ⟨hc, hf⟩ => T_101666 (R := Rᵐᵒᵖ) ⟨(P_149.symmetric hc),
    hf⟩

end DartLean
