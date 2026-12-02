module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Socle.MinIdealSocle
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-! # Left FPF rings with ACC on both annihilator sides have finitely generated right socle

Element-level throughout. `MinR s` says that `s R` is a minimal right ideal (`s ≠ 0`, and every
nonzero `s x` regenerates `s`). The right socle is `Ring.socle Rᵐᵒᵖ`.

* `exists_min_rann` — ACC on left annihilators (`P_89.left`) gives minimal right annihilators.
* `exists_dual` — for `s R` minimal there are `aⱼ, eⱼ` with `s aⱼ eₗ = δⱼₗ s` and
  `r(s a₁, …, s aₘ) = r(s R)`.
* `exists_separating` — **finite separation** (left FPF only): if `vᵢ R` are independent with
  `r(vᵢ) = r(s)`, some `b` kills all `vᵢ` but one. The test module is
  `Rⁱ ⧸ ∑ⱼ R (vᵢ aⱼ)ᵢ`: its maps to `R` land in the proper ideal `r(s R)`, so it is not faithful.
* `exists_type` — if `r(F) ⊆ r(t)` for a finite `F` of minimal-right-ideal generators, then
  some `t a` has `r(t a) = r(f)` with `f ∈ F`.
* `not_indep_of_type` — ACC on right annihilators (`P_89.right`) bounds each isotypic family.
* **`fg_rightSocle`** — left FPF ∧ `P_89.left` ∧ `P_89.right` ⟹ `(Ring.socle Rᵐᵒᵖ).FG`.
-/

universe u

namespace DartLean.FPFRightSocle

open MulOpposite

variable {R : Type u} [Ring R]

/-- `s R` is a minimal right ideal. -/
def MinR (s : R) : Prop := s ≠ 0 ∧ ∀ x, s * x ≠ 0 → ∃ y, s * x * y = s

/-- The right annihilator of a set. -/
def rann (X : Set R) : Set R := {x | ∀ y ∈ X, y * x = 0}

/-- The left annihilator of a set. -/
def lann (X : Set R) : Set R := {a | ∀ x ∈ X, a * x = 0}

theorem rann_lann_rann (X : Set R) : rann (lann (rann X)) = rann X := by
  ext x
  refine ⟨fun hx y hy => hx y fun z hz => hz y hy, fun hx a ha => ha x hx⟩

/-- **DCC on right annihilators.** Under ACC on left annihilators every nonempty family of sets
has a member with minimal right annihilator. -/
theorem exists_min_rann (h : P_89.left R) (Q : Set R → Prop) (hne : ∃ X, Q X) :
    ∃ X, Q X ∧ ∀ Y, Q Y → rann Y ⊆ rann X → rann X ⊆ rann Y := by
  by_contra hcon
  push Not at hcon
  choose! nxt hnxt using hcon
  obtain ⟨X₀, h₀⟩ := hne
  let seq : ℕ → Set R := fun n => nxt^[n] X₀
  have hP : ∀ n, Q (seq n) := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact (hnxt _ ih).1
  have hsucc : ∀ n, seq (n + 1) = nxt (seq n) := fun n => by
    simp only [seq, Function.iterate_succ_apply']
  have hmono : ∀ n, lann (rann (seq n)) ⊆ lann (rann (seq (n + 1))) := by
    intro n a ha x hx
    rw [hsucc] at hx
    exact ha x ((hnxt _ (hP n)).2.1 hx)
  obtain ⟨n, hn⟩ := h (fun n => lann (rann (seq n))) (fun n => ⟨_, rfl⟩) hmono
  apply (hnxt _ (hP n)).2.2
  rw [← hsucc, ← rann_lann_rann (seq n), ← rann_lann_rann (seq (n + 1))]
  exact fun x hx a ha => hx a (hn ha)

theorem mem_rann_range {m : ℕ} (f : Fin m → R) (x : R) :
    x ∈ rann (Set.range f) ↔ ∀ j, f j * x = 0 := by
  simp [rann]

/-- **Dual elements.** For `s R` minimal there are `aⱼ, eⱼ` with `s aⱼ eₗ = δⱼₗ s` and
`r(s a₁, …, s aₘ) ⊆ r(s R)`. -/
theorem exists_dual (h : P_89.left R) {s : R} (hs : MinR s) :
    ∃ (m : ℕ) (a e : Fin m → R), (∀ j l, s * a j * e l = if j = l then s else 0) ∧
      ∀ x, (∀ j, s * a j * x = 0) → ∀ y, s * y * x = 0 := by
  obtain ⟨X, ⟨m, a, e, hae, rfl⟩, hmin⟩ := exists_min_rann h
    (fun X => ∃ (m : ℕ) (a e : Fin m → R), (∀ j l, s * a j * e l = if j = l then s else 0) ∧
      X = Set.range fun j => s * a j) ⟨_, 0, Fin.elim0, Fin.elim0, fun j => j.elim0, rfl⟩
  refine ⟨m, a, e, hae, fun k hk y => ?_⟩
  by_contra hne
  obtain ⟨u, hu⟩ := hs.2 (y * k) (by rwa [← mul_assoc])
  have hu' : s * y * (k * u) = s := by
    rw [show s * y * (k * u) = s * (y * k) * u by simp only [mul_assoc], hu]
  let a' : Fin (m + 1) → R := Fin.cons y a
  let e' : Fin (m + 1) → R := Fin.cons (k * u) fun l => e l - k * u * (y * e l)
  have hae' : ∀ j l, s * a' j * e' l = if j = l then s else 0 := by
    intro j l
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) l
    · simpa [a', e'] using hu'
    · simp only [a', e', Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero l).symm, ite_false,
        mul_sub]
      rw [show s * y * (k * u * (y * e l)) = s * y * (k * u) * (y * e l) by
        simp only [mul_assoc], hu',
        ← mul_assoc, sub_self]
    · simp only [a', e', Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← mul_assoc, hk j, zero_mul]
    · simp only [a', e', Fin.cons_succ, Fin.succ_inj, mul_sub, hae j l]
      rw [show s * a j * (k * u * (y * e l)) = s * a j * k * (u * (y * e l)) by
          simp only [mul_assoc],
        hk j, zero_mul, sub_zero]
  have hk' := hmin _ ⟨m + 1, a', e', hae', rfl⟩ (fun x hx => by
    rw [mem_rann_range] at hx ⊢
    intro j
    simpa [a'] using hx j.succ) ((mem_rann_range _ _).2 hk)
  rw [mem_rann_range] at hk'
  exact hne (by simpa [a'] using hk' 0)


/-- **Finite separation** (left FPF only). Let `s ≠ 0` carry dual elements `aⱼ, eₗ`, and let
`vᵢ` (`i : ι`, finite) have `r(vᵢ) = r(s)` and independent right ideals `vᵢ R`. Then some `b`
kills every `vᵢ` with `i ≠ i₀` but not `v i₀`. -/
theorem exists_separating (hfpf : P_79.left R) {s : R} (hs : s ≠ 0) {m : ℕ} (a e : Fin m → R)
    (hae : ∀ j l, s * a j * e l = if j = l then s else 0)
    (hspan : ∀ x, (∀ j, s * a j * x = 0) → ∀ y, s * y * x = 0)
    {ι : Type} [Fintype ι] (v : ι → R) (hv : ∀ i x, v i * x = 0 ↔ s * x = 0)
    (hind : ∀ c : ι → R, ∑ i, v i * c i = 0 → ∀ i, v i * c i = 0) (i₀ : ι) :
    ∃ b, b * v i₀ ≠ 0 ∧ ∀ i, i ≠ i₀ → b * v i = 0 := by
  classical
  let ρ : Fin m → ι → R := fun j i => v i * a j
  let N : Submodule R (ι → R) := Submodule.span R (Set.range ρ)
  -- every map from the test module to `R` lands in `r(s R)`
  have hmap : ∀ g : ((ι → R) ⧸ N) →ₗ[R] R, ∀ z, ∀ y, s * y * g z = 0 := by
    intro g z y
    let g' := g ∘ₗ N.mkQ
    let p : ι → R := fun i => g' fun j => if i = j then 1 else 0
    have hp : ∀ i y, s * y * p i = 0 := by
      intro i
      refine hspan _ fun j => ?_
      have hzero : g' (ρ j) = 0 := by
        change g (N.mkQ (ρ j)) = 0
        rw [Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨j, rfl⟩), map_zero]
      rw [LinearMap.pi_apply_eq_sum_univ] at hzero
      have := hind (fun i => a j * p i) (by simpa [ρ, smul_eq_mul, mul_assoc] using hzero) i
      rw [hv, ← mul_assoc] at this
      exact this
    obtain ⟨w, rfl⟩ := N.mkQ_surjective z
    change s * y * g' w = 0
    rw [LinearMap.pi_apply_eq_sum_univ, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_eq_mul, show s * y * (w i * g' fun j => if i = j then 1 else 0) =
      s * (y * w i) * p i by simp only [p, mul_assoc]]
    exact hp i _
  obtain ⟨c, hc0, hc⟩ : ∃ c : R, c ≠ 0 ∧ ∀ z : (ι → R) ⧸ N, c • z = 0 := by
    by_contra hcon
    push Not at hcon
    have hfa : FaithfulSMul R ((ι → R) ⧸ N) := ⟨fun {r₁ r₂} h => by
      by_contra hne
      obtain ⟨z, hz⟩ := hcon (r₁ - r₂) (sub_ne_zero.mpr hne)
      exact hz (by rw [sub_smul, h z, sub_self])⟩
    obtain ⟨n, f, hf⟩ := hfpf _ (Module.Finite.quotient R N) hfa
    obtain ⟨z, hz⟩ := hf 1
    have hsum : f z = ∑ l, f (Pi.single l (z l)) := by rw [← map_sum, Finset.univ_sum_single]
    have h0 : s * 1 * f z = 0 := by
      rw [hsum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ =>
        hmap (f ∘ₗ LinearMap.single R (fun _ => (ι → R) ⧸ N) l) (z l) 1
    rw [hz, mul_one, mul_one] at h0
    exact hs h0
  have hmem : c • (Pi.single i₀ 1 : ι → R) ∈ N := by
    have := hc (N.mkQ (Pi.single i₀ 1))
    rw [← map_smul, Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.mk_eq_zero N).1 this
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
  have hcoord : ∀ i, ∑ j, b j * (v i * a j) = if i = i₀ then c else 0 := by
    intro i
    have := congrFun hb i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ρ] at this
    rw [this, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hδ : ∀ i j l, v i * a j * e l = if j = l then v i else 0 := by
    intro i j l
    have h1 : s * (a j * e l - if j = l then 1 else 0) = 0 := by
      rw [mul_sub, ← mul_assoc, hae]
      split_ifs <;> simp
    have h2 := (hv i _).2 h1
    rw [mul_sub, ← mul_assoc, sub_eq_zero] at h2
    rw [h2]
    split_ifs <;> simp
  have hkill : ∀ i, i ≠ i₀ → ∀ l, b l * v i = 0 := by
    intro i hi l
    have := congrArg (· * e l) (hcoord i)
    simp only [hi, ite_false, zero_mul, Finset.sum_mul] at this
    rw [← this]
    simp only [mul_assoc, hδ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum0 : ∑ j, b j * (v i₀ * a j) ≠ 0 := by rw [hcoord]; simpa using hc0
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
  exact ⟨b j, fun h => hj (by rw [← mul_assoc, h, zero_mul]), fun i hi => hkill i hi j⟩

/-- **Isotypic type.** If `r(F) ⊆ r(t)` for a finite set `F` of generators of minimal right
ideals and `t ≠ 0`, then some `t a` has the same right annihilator as some `f ∈ F`. -/
theorem exists_type (F : Finset R) (hF : ∀ f ∈ F, MinR f) {t : R} (ht : t ≠ 0)
    (hle : ∀ x, (∀ f ∈ F, f * x = 0) → t * x = 0) :
    ∃ f ∈ F, ∃ a, ∀ x, t * a * x = 0 ↔ f * x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd (by simpa using hle 1) ht
  | insert f₁ F hf₁F ih =>
    by_cases hc : ∀ x, (∀ f ∈ F, f * x = 0) → t * x = 0
    · obtain ⟨f, hf, a, ha⟩ := ih (fun f hf => hF f (Finset.mem_insert_of_mem hf)) hc
      exact ⟨f, Finset.mem_insert_of_mem hf, a, ha⟩
    push Not at hc
    obtain ⟨y, hyK, hty⟩ := hc
    have hK : ∀ x, (∀ f ∈ F, f * x = 0) → f₁ * x = 0 → t * x = 0 := fun x hx h1 =>
      hle x (Finset.forall_mem_insert _ _ _ |>.2 ⟨h1, hx⟩)
    have hf₁ := hF f₁ (Finset.mem_insert_self _ _)
    have hfy : f₁ * y ≠ 0 := fun h => hty (hK y hyK h)
    obtain ⟨z, hz⟩ := hf₁.2 y hfy
    have haK : ∀ f ∈ F, f * (y * z) = 0 := fun f hf => by rw [← mul_assoc, hyK f hf, zero_mul]
    have hfa : f₁ * (y * z) = f₁ := by rw [← mul_assoc, hz]
    refine ⟨f₁, Finset.mem_insert_self _ _, y * z, fun x => ⟨fun htx => ?_, fun hfx => ?_⟩⟩
    · by_contra hfx
      have h1 : f₁ * (y * z * x) ≠ 0 := by rwa [← mul_assoc, hfa]
      obtain ⟨w, hw⟩ := hf₁.2 _ h1
      have hk : ∀ f ∈ F, f * (y - y * z * x * w * y) = 0 := fun f hf => by
        rw [mul_sub, hyK f hf, show f * (y * z * x * w * y) = f * (y * z) * (x * w * y) by
          simp only [mul_assoc], haK f hf, zero_mul, sub_zero]
      have hk1 : f₁ * (y - y * z * x * w * y) = 0 := by
        rw [mul_sub, show f₁ * (y * z * x * w * y) = f₁ * (y * z * x) * w * y by
          simp only [mul_assoc], hw, sub_self]
      have := hK _ hk hk1
      rw [mul_sub, show t * (y * z * x * w * y) = t * (y * z) * x * (w * y) by
        simp only [mul_assoc], htx, zero_mul, sub_zero] at this
      exact hty this
    · rw [mul_assoc]
      refine hK (y * z * x) (fun f hf => ?_) ?_
      · rw [← mul_assoc, haK f hf, zero_mul]
      · rw [← mul_assoc, hfa, hfx]

/-- Independence of the right ideals `v i R`, `i : ℕ`. -/
def Indep (v : ℕ → R) : Prop :=
  ∀ (S : Finset ℕ) (c : ℕ → R), ∑ i ∈ S, v i * c i = 0 → ∀ i ∈ S, v i * c i = 0

theorem Indep.comp {v : ℕ → R} (hv : Indep v) {e : ℕ → ℕ} (he : e.Injective) :
    Indep (v ∘ e) := by
  intro S c hS i hi
  have key := hv (S.map ⟨e, he⟩) (Function.extend e c 0)
    (by rw [Finset.sum_map]; simpa [he.extend_apply] using hS) (e i) (Finset.mem_map_of_mem _ hi)
  simpa [he.extend_apply] using key

/-- **Bounded isotypic families.** Under left FPF and ACC on right annihilators there is no
infinite independent sequence `v n R` with `r(v n) = r(s)`. -/
theorem not_indep_of_type (hfpf : P_79.left R) (hacc : P_89.right R) {s : R} (hs : s ≠ 0)
    {m : ℕ} (a e : Fin m → R) (hae : ∀ j l, s * a j * e l = if j = l then s else 0)
    (hspan : ∀ x, (∀ j, s * a j * x = 0) → ∀ y, s * y * x = 0) (v : ℕ → R)
    (hv : ∀ n x, v n * x = 0 ↔ s * x = 0) (hind : Indep v) : False := by
  have hsep : ∀ n, ∃ b, b * v n ≠ 0 ∧ ∀ i < n, b * v i = 0 := by
    intro n
    obtain ⟨b, hb, hb'⟩ := exists_separating hfpf hs a e hae hspan
      (fun i : Fin (n + 1) => v i) (fun i x => hv i x) (fun c hc i => by
        have := hind (Finset.range (n + 1)) (fun j => if h : j < n + 1 then c ⟨j, h⟩ else 0)
          (by rw [Finset.sum_range]; simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using hc) i
          (Finset.mem_range.2 i.isLt)
        simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using this) (Fin.last n)
    exact ⟨b, hb, fun i hi => hb' ⟨i, by omega⟩ (fun h => by
      rw [Fin.ext_iff] at h; simp at h; omega)⟩
  choose b hb using hsep
  let L : ℕ → Set R := fun n => {x | ∀ i < n, x * v i = 0}
  obtain ⟨n, hn⟩ := hacc (fun n => MulOpposite.unop ⁻¹' rann (L n))
    (fun n => ⟨MulOpposite.op '' L n, by
      ext y
      simp only [Set.mem_preimage, rann, Set.mem_ofPred_eq, Set.forall_mem_image]
      refine forall₂_congr fun x _ => ?_
      rw [← MulOpposite.op_injective.eq_iff, MulOpposite.op_mul, MulOpposite.op_unop,
        MulOpposite.op_zero]⟩)
    (fun n y hy x hx => hy x fun i hi => hx i (by omega))
  have hvn : MulOpposite.op (v n) ∈ MulOpposite.unop ⁻¹' rann (L (n + 1)) :=
    fun x hx => hx n (by omega)
  exact (hb n).1 (hn hvn (b n) (hb n).2)

/-- **Bridge to `Ring.socle Rᵐᵒᵖ`.** A finite set of generators of minimal right ideals whose
right span contains every generator of a minimal right ideal spans the right socle. -/
theorem fg_of_spanning {X : Set R} (hX : X.Finite) (hXm : ∀ f ∈ X, MinR f)
    (hsp : ∀ t, MinR t → op t ∈ Ideal.span (op '' X)) : (Ring.socle Rᵐᵒᵖ).FG := by
  have hatom : ∀ f, MinR f → IsAtom (Ideal.span {op f} : Ideal Rᵐᵒᵖ) := by
    intro f hf
    refine isAtom_span_singleton_of_regenerates (by simpa using hf.1) fun z hz hz0 => ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hne : f * unop c ≠ 0 := fun h => hz0 (by apply unop_injective; simpa using h)
    obtain ⟨y, hy⟩ := hf.2 _ hne
    exact Ideal.mem_span_singleton'.2 ⟨op y, by apply unop_injective; simpa [mul_assoc] using hy⟩
  have heq : Ring.socle Rᵐᵒᵖ = Ideal.span (op '' X) := by
    apply le_antisymm
    · rw [socle_eq_sSup_atoms]
      refine sSup_le fun A hA => ?_
      obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
      have hAx : ∀ x ∈ A, x ≠ 0 → A = Ideal.span {x} := fun x hxA hx0 =>
        ((hA.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).2 hxA)).resolve_left
          (by simpa using hx0)).symm
      have hmin : MinR (unop x) := by
        refine ⟨by simpa using hx0, fun r hr => ?_⟩
        have hm : op r * x ∈ A := A.mul_mem_left _ hxA
        have h0 : op r * x ≠ 0 := fun h => hr (by apply op_injective; simpa using h)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hAx _ hm h0 ▸ hxA)
        exact ⟨unop c, by apply op_injective; simpa [mul_assoc] using hc⟩
      rw [hAx x hxA hx0, Ideal.span_le, Set.singleton_subset_iff]
      simpa using hsp _ hmin
    · rw [Ideal.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, socle_eq_sSup_atoms]
      exact le_sSup (show _ ∈ {p : Ideal Rᵐᵒᵖ | IsAtom p} from hatom f (hXm f hf))
        (Ideal.mem_span_singleton_self _)
  rw [heq]
  exact Submodule.fg_span (hX.image _)

/-- **Left FPF with ACC on left and right annihilators has finitely generated right socle.** -/
theorem fg_rightSocle (hfpf : P_79.left R) (hl : P_89.left R) (hr : P_89.right R) :
    (Ring.socle Rᵐᵒᵖ).FG := by
  classical
  by_contra hfg
  have key : ∀ X : Set R, X.Finite → (∀ f ∈ X, MinR f) →
      ∃ t, MinR t ∧ op t ∉ Ideal.span (op '' X) := by
    intro X hX hXm
    by_contra h
    push Not at h
    exact hfg (fg_of_spanning hX hXm h)
  choose! nxt hnxt using key
  let T : ℕ → Set R := fun n => Nat.rec ∅ (fun _ X => insert (nxt X) X) n
  have hT : ∀ n, (T n).Finite ∧ ∀ f ∈ T n, MinR f := by
    intro n
    induction n with
    | zero => exact ⟨Set.finite_empty, by simp [T]⟩
    | succ n ih =>
      refine ⟨ih.1.insert _, ?_⟩
      change ∀ f ∈ insert (nxt (T n)) (T n), MinR f
      rintro f (rfl | hf)
      · exact (hnxt _ ih.1 ih.2).1
      · exact ih.2 f hf
  let t : ℕ → R := fun n => nxt (T n)
  have htmin : ∀ n, MinR (t n) := fun n => (hnxt _ (hT n).1 (hT n).2).1
  have htnot : ∀ n, op (t n) ∉ Ideal.span (op '' T n) := fun n => (hnxt _ (hT n).1 (hT n).2).2
  have hmemT : ∀ i n, i < n → t i ∈ T n := by
    intro i n hin
    induction n with
    | zero => omega
    | succ n ih =>
      change t i ∈ insert (nxt (T n)) (T n)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hin with h | rfl
      · exact Set.mem_insert_of_mem _ (ih h)
      · exact Set.mem_insert _ _
  have hind : Indep t := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => intro c _ i hi; simp at hi
    | insert n S hlt ih =>
      intro c hsum i hi
      have hn : n ∉ S := fun h => lt_irrefl _ (hlt n h)
      rw [Finset.sum_insert hn] at hsum
      have htn : t n * c n = 0 := by
        by_contra h0
        obtain ⟨u, hu⟩ := (htmin n).2 _ h0
        apply htnot n
        have : t n = ∑ i ∈ S, t i * (-(c i * u)) := by
          rw [← hu, eq_neg_of_add_eq_zero_left hsum, neg_mul, Finset.sum_mul,
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_neg, mul_assoc]
        rw [this, Finset.op_sum]
        refine Ideal.sum_mem _ fun i hi => ?_
        rw [MulOpposite.op_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t i, hmemT i n (hlt i hi), rfl⟩)
      rw [htn, zero_add] at hsum
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact htn
      · exact ih c hsum i hi
  obtain ⟨_, ⟨F₀, hF₀, rfl⟩, hFmin⟩ := exists_min_rann hl
    (fun X => ∃ F : Finset R, (∀ f ∈ F, MinR f) ∧ X = ↑F) ⟨_, ∅, by simp, rfl⟩
  have hdom : ∀ t', MinR t' → ∀ x, (∀ f ∈ F₀, f * x = 0) → t' * x = 0 := by
    intro t' ht' x hx
    by_contra hne
    have := hFmin _ ⟨insert t' F₀, fun f hf => ?_, rfl⟩ (fun z hz y hy => hz y (by simp [hy]))
      (show x ∈ rann (F₀ : Set R) from fun y hy => hx y hy)
    · exact hne (this t' (by simp))
    · rcases Finset.mem_insert.1 hf with rfl | hf
      exacts [ht', hF₀ f hf]
  have htype : ∀ n, ∃ f ∈ F₀, ∃ a, ∀ x, t n * a * x = 0 ↔ f * x = 0 := fun n =>
    exists_type F₀ hF₀ (htmin n).1 (hdom _ (htmin n))
  choose f hfF a ha using htype
  let g : ℕ → F₀ := fun n => ⟨f n, hfF n⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber g
  have hS : (g ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨e, he, hfe⟩ : ∃ e : ℕ → ℕ, e.Injective ∧ ∀ k, f (e k) = y :=
    ⟨_, Nat.nth_injective hS, fun k => Subtype.ext_iff.mp (Nat.nth_mem_of_infinite hS k)⟩
  obtain ⟨m, a', e', hae, hspan⟩ := exists_dual hl (hF₀ _ y.property)
  refine not_indep_of_type hfpf hr (hF₀ _ y.property).1 a' e' hae hspan
    (fun k => t (e k) * a (e k)) (fun k x => ?_) ?_
  · rw [ha, hfe]
  · intro S' c hc k hk
    have := (hind.comp he) S' (fun k => a (e k) * c k)
      (by simpa [mul_assoc] using hc) k hk
    simpa [mul_assoc] using this

end DartLean.FPFRightSocle
