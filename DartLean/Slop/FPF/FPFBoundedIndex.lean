module

public import DartLean.Slop.FPF.FPFSemiprimeOre
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.FiniteLength

@[expose] public section

/-! # Semiprime left FPF rings have bounded index

**Theorem** (`FPFBoundedIndex.exists_pow_eq_zero`).  If `B` is semiprime and left FPF, there is
one `n` with `a ^ n = 0` for every nilpotent `a ∈ B`.

This is the bounded-index half of C. Faith and S. Page, *FPF Ring Theory*, LMS LN 88 (1984),
Theorem 3.5 with Corollary 3.11E/3.14A (`Q = Qˡ_max(B)` is regular, self-injective and FPF, hence
of bounded index), proved through the Pierce stalks of `FPFSemiprimeOre`:

* `pow_eq_zero_of_sum_eq_one` — abstract: if `1 = ∑_{i<n} gᵢ` in a ring `S` and each `S gᵢ` is
  `0` or simple, then `S` has length `≤ n` and every nilpotent `x` has `x ^ n = 0` (the chain
  `S ⊇ S x ⊇ S x² ⊇ ⋯` is strict until it reaches `0`).
* `stalk_span_isSimpleModule` — on the stalk `Q / I_𝔪`, the image of an abelian idempotent spans a
  zero or simple left ideal (extracted from `FPFSemiprimeOre.isSemisimpleRing_stalk`).
* `eq_zero_of_forall_stalkπ` — an element of `Q` vanishing on every stalk is zero.
* With `1 = ∑_{i<n} gᵢ` abelian (`exists_orthogonal_abelian_sum_maxLeftQuotientRing`), every
  nilpotent `q ∈ Q` has `q ^ n = 0` on every stalk, hence in `Q`, hence in `B`.
-/

universe u

namespace DartLean

namespace FPFBoundedIndex

/-! ### Rings that are a sum of `n` zero-or-simple cyclic left ideals -/

section Abstract

variable {S : Type*} [Ring S]

/-- If `1 = ∑_{i<n} gᵢ` and each `S gᵢ` is `0` or simple, then `S` has left length at most `n`. -/
theorem length_le_of_sum_eq_one {n : ℕ} (G : Fin n → S) (hsum : ∑ i, G i = 1)
    (hG : ∀ i, G i ≠ 0 → IsSimpleModule S (Submodule.span S {G i})) :
    Module.length S S ≤ n := by
  let φ : (Π i, Submodule.span S {G i}) →ₗ[S] S :=
    ∑ i, (Submodule.span S {G i}).subtype ∘ₗ LinearMap.proj i
  have hφ : Function.Surjective φ := by
    intro s
    refine ⟨fun i => ⟨s * G i, Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)⟩, ?_⟩
    simp only [φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Submodule.coe_subtype]
    rw [← Finset.mul_sum, hsum, mul_one]
  refine (Module.length_le_of_surjective φ hφ).trans ?_
  rw [Module.length_pi_of_fintype]
  calc ∑ i, Module.length S (Submodule.span S {G i}) ≤ ∑ _i : Fin n, (1 : ℕ∞) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : G i = 0
        · have : Submodule.span S {G i} = ⊥ := by rw [h, Submodule.span_singleton_eq_bot]
          rw [this, Module.length_bot]
          exact zero_le_one
        · have := hG i h
          rw [Module.length_eq_one]
    _ = n := by simp

/-- In a ring of finite left length `≤ n`, every nilpotent `x` has `x ^ n = 0`. -/
theorem pow_eq_zero_of_length_le {n : ℕ} (hlen : Module.length S S ≤ n) {x : S}
    (hx : IsNilpotent x) : x ^ n = 0 := by
  have hfin : IsFiniteLength S S :=
    Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hlen)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  obtain ⟨m, hm⟩ := hx
  set L : ℕ → Submodule S S := fun k => Submodule.span S {x ^ k} with hL
  -- `L (k + 1) < L k` as long as `x ^ k ≠ 0`.
  have hlt : ∀ k, x ^ k ≠ 0 → L (k + 1) < L k := by
    intro k hk
    refine lt_of_le_of_ne ?_ fun heq => hk ?_
    · rw [Submodule.span_singleton_le_iff_mem, pow_succ']
      exact Submodule.smul_mem _ x (Submodule.mem_span_singleton_self _)
    · have hmem : x ^ k ∈ L (k + 1) := heq ▸ Submodule.mem_span_singleton_self _
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hmem
      rw [smul_eq_mul] at hy
      have hj : ∀ j : ℕ, x ^ k = y ^ j * x ^ (k + j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          calc x ^ k = y * x ^ k * x := by rw [mul_assoc, ← pow_succ, hy]
            _ = y * (y ^ j * x ^ (k + j)) * x := by rw [← ih]
            _ = y ^ (j + 1) * x ^ (k + (j + 1)) := by
              rw [pow_succ', ← add_assoc, pow_succ]; noncomm_ring
      rw [hj m, pow_add, hm, mul_zero, mul_zero]
  by_contra hne
  have hheight : ∀ d i : ℕ, i + d = n → ((d : ℕ∞) + 1) ≤ Order.height (L i) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [add_zero] at hi
      subst hi
      have hbot : (⊥ : Submodule S S) < L i := by
        rw [bot_lt_iff_ne_bot, Ne, Submodule.span_singleton_eq_bot]
        exact hne
      have := Submodule.height_strictMono hbot
      rw [Order.height_bot] at this
      simpa using Order.add_one_le_of_lt this
    | succ d ih =>
      intro i hi
      have hxi : x ^ i ≠ 0 := by
        intro h0
        apply hne
        rw [← hi, pow_add, h0, zero_mul]
      have h1 := ih (i + 1) (by omega)
      have h2 := Order.add_one_le_of_lt (Submodule.height_strictMono (hlt i hxi))
      calc ((d + 1 : ℕ) : ℕ∞) + 1 = ((d : ℕ∞) + 1) + 1 := by push_cast; ring
        _ ≤ Order.height (L (i + 1)) + 1 := by gcongr
        _ ≤ Order.height (L i) := h2
  have h0 := hheight n 0 (zero_add n)
  have hL0 : L 0 = ⊤ := by
    simp only [hL, pow_zero]
    exact Ideal.span_singleton_one
  rw [hL0, ← Module.length_eq_height] at h0
  have := h0.trans hlen
  norm_cast at this
  omega

/-- If `1 = ∑_{i<n} gᵢ` and each `S gᵢ` is `0` or simple, every nilpotent `x ∈ S` has
`x ^ n = 0`. -/
theorem pow_eq_zero_of_sum_eq_one {n : ℕ} (G : Fin n → S) (hsum : ∑ i, G i = 1)
    (hG : ∀ i, G i ≠ 0 → IsSimpleModule S (Submodule.span S {G i})) {x : S}
    (hx : IsNilpotent x) : x ^ n = 0 :=
  pow_eq_zero_of_length_le (length_le_of_sum_eq_one G hsum hG) hx

end Abstract

/-! ### The stalks of `Qˡ_max(B)` -/

open MaxLeftQuotientRing FlatEpi FPFQuot FPFSemiprimeOre

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-- On the stalk `Q / I_𝔪`, the image of an abelian idempotent `g` spans a zero or simple left
ideal.  (The same argument is inlined in `FPFSemiprimeOre.isSemisimpleRing_stalk`.) -/
theorem stalk_span_isSimpleModule (𝔪 : Ideal (Subring.center B)) [𝔪.IsPrime] (hsp : P_11 B)
    (hfpf : P_79.{u}.left B) {g : Q} (hgi : IsIdempotentElem g) (hgab : IsAbelianIdem g)
    (hne : stalkπ 𝔪 g ≠ 0) :
    IsSimpleModule (stalkIdeal 𝔪).ringCon.Quotient
      (Submodule.span (stalkIdeal 𝔪).ringCon.Quotient {stalkπ 𝔪 g}) := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  have hregS := isVonNeumannRegular_stalk 𝔪 hns
  rw [isSimpleModule_iff_isAtom]
  set G := stalkπ 𝔪 g
  have hG : G * G = G := by rw [← map_mul, hgi.eq]
  refine ⟨by rwa [Ne, Submodule.span_singleton_eq_bot], fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨l, hlL, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hL.le hlL)
  rw [smul_eq_mul] at hr
  have hlG : l * G = l := by rw [← hr, mul_assoc, hG]
  obtain ⟨y, hy⟩ := hregS l
  rcases stalk_corner 𝔪 hsp hfpf hgi hgab (y * l) with h0 | ⟨z, hz⟩
  · refine hl0 ?_
    calc l = l * G * y * (l * G) := by rw [hlG, ← hy]
      _ = l * (G * (y * l) * G) := by noncomm_ring
      _ = 0 := by rw [h0, mul_zero]
  · refine hL.not_ge ?_
    rw [Submodule.span_singleton_le_iff_mem, show G = z * (G * (y * l) * G) from hz.symm]
    have : z * (G * (y * l) * G) = (z * G * y) * (l * G) := by noncomm_ring
    rw [this, hlG]
    exact L.smul_mem _ hlL

/-- An element of `Q` that vanishes on the stalk at every maximal ideal of the centre is `0`. -/
theorem eq_zero_of_forall_stalkπ (q : Q)
    (h : ∀ 𝔪 : Ideal (Subring.center B), 𝔪.IsMaximal → stalkπ 𝔪 q = 0) : q = 0 := by
  classical
  let E : Set (Subring.center B) := {w | w * w = w ∧ q * ofCenter w = 0}
  have hE0 : (0 : Subring.center B) ∈ E := ⟨by simp, by simp⟩
  have hEjoin : ∀ w₁ ∈ E, ∀ w₂ ∈ E, w₁ + w₂ - w₁ * w₂ ∈ E := by
    rintro w₁ ⟨hw₁, hq₁⟩ w₂ ⟨hw₂, hq₂⟩
    refine ⟨join_idem hw₁ hw₂, ?_⟩
    rw [map_sub, map_add, map_mul, mul_sub, mul_add, ← mul_assoc, hq₁, hq₂]
    simp
  have hEfin : ∀ F : Finset (Subring.center B), ↑F ⊆ E → ∃ e ∈ E, ∀ f ∈ F, f * e = f := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨0, hE0, by simp⟩
    | insert f F hf ih =>
      intro hFE
      obtain ⟨e, he, hFe⟩ := ih fun x hx => hFE (Finset.mem_insert_of_mem hx)
      have hfE : f ∈ E := hFE (Finset.mem_insert_self f F)
      refine ⟨e + f - e * f, hEjoin e he f hfE, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · linear_combination (1 - e) * hfE.1
      · linear_combination (1 - f) * hFe x hx
  by_cases h1 : (1 : Subring.center B) ∈ Ideal.span E
  · obtain ⟨F, hFE, hF⟩ := Submodule.mem_span_finite_of_mem_span h1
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
    have := he.2
    rwa [he1, map_one, mul_one] at this
  · exfalso
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).mpr h1)
    obtain ⟨z, hz, hzm, hqz⟩ := (stalkπ_eq_zero_iff 𝔪 q).mp (h 𝔪 h𝔪)
    have hw : (1 - z) ∈ E := by
      refine ⟨by linear_combination hz, ?_⟩
      rw [map_sub, map_one, mul_sub, mul_one, hqz, sub_self]
    have : (1 : Subring.center B) ∈ 𝔪 := by
      have := 𝔪.add_mem hzm (hle (Ideal.subset_span hw))
      rwa [add_sub_cancel] at this
    exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr this)

/-- **Semiprime left FPF rings have bounded index** (Faith–Page 3.5 + 3.11E/3.14A): there is `n`
with `a ^ n = 0` for every nilpotent `a`. -/
theorem exists_pow_eq_zero (hsp : P_11 B) (hfpf : P_79.{u}.left B) :
    ∃ n : ℕ, ∀ a : B, IsNilpotent a → a ^ n = 0 := by
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  obtain ⟨n, g, hgi, hgab, -, -, hgsum⟩ :=
    exists_orthogonal_abelian_sum_maxLeftQuotientRing hns hfpf (f := (1 : Q))
      IsIdempotentElem.one
  refine ⟨n, fun a ha => ofRing_injective ?_⟩
  rw [map_pow, map_zero]
  refine eq_zero_of_forall_stalkπ _ fun 𝔪 h𝔪 => ?_
  have := h𝔪.isPrime
  rw [map_pow]
  refine pow_eq_zero_of_sum_eq_one (fun i => stalkπ 𝔪 (g i)) ?_
    (fun i hne => stalk_span_isSimpleModule 𝔪 hsp hfpf (hgi i) (hgab i) hne)
    ((ha.map ofRing).map (stalkπ 𝔪))
  rw [← map_sum, hgsum, map_one]

end FPFBoundedIndex

end DartLean
