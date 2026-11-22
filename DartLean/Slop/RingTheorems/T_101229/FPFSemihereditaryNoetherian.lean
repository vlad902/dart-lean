module

public import DartLean.Slop.FPF.FPFNoetherianSemiprime

@[expose] public section

universe u

namespace DartLean

/-! # Left Noetherian, right FPF, right semihereditary rings are left FPF

The engine of `T_101229`, stated for `S` (the rule's `Rᵐᵒᵖ`).

* `exists_surjective_of_projective` — **dual trick**: over a prime right FPF ring a nonzero f.g.
  projective left module is a generator (its dual is f.g. faithful, and the module is reflexive).
* `exists_mul_mem_of_leftFPF` — Faith–Page 1.13B: in a left FPF ring `R a` contains `t R`,
  `t ≠ 0`, for left regular `a`.
* `exists_mul_mem_of_regular` — **conductor lemma**: prime, left Noetherian, left
  semihereditary, right FPF, left Ore ⟹ `S a` contains a nonzero ideal for regular `a`.
* `P_79_left_of_criterion` — the "if" half of Faith–Page 4.7 (left-handed) for prime rings with a
  semisimple classical left quotient ring: right Ore + left bounded + nonzero f.g. left ideals are
  generators ⟹ left FPF.
* `P_71_left_of_P_71_right_of_P_64_left` — Small's theorem, Noetherian form.
* `P_79_left_of_prime`, `P_79_left_of_semiprime` — assembly (block decomposition).
-/

namespace FPFSHNoeth

open MulOpposite OreLocalization

section Dual

variable {S : Type u} [Ring S]

/-- **The dual trick.**  Over a prime ring `S` that is FPF on the *right*, every nonzero finitely
generated projective *left* module `U` is a generator: its dual `U* = Hom_S(U, S)` is a f.g.
faithful right module, so it generates, and since `U` is reflexive every map `U* → S` is
evaluation at an element of `U`. -/
theorem exists_surjective_of_projective (h9 : P_9 S) (hfr : P_79.{u}.right S)
    (U : Type u) [AddCommGroup U] [Module S U] [Module.Finite S U] [Module.Projective S U]
    (hU : ∃ u : U, u ≠ 0) :
    ∃ (n : ℕ) (f : (Fin n → U) →ₗ[S] S), Function.Surjective f := by
  classical
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S U
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  set ub : Fin k → U := fun i => π (Pi.single i 1) with hub
  set φb : Fin k → (U →ₗ[S] S) := fun i => LinearMap.proj i ∘ₗ σ with hφb
  have hexp : ∀ u : U, u = ∑ i, φb i u • ub i := by
    intro u
    have hu : u = π (σ u) := by rw [← LinearMap.comp_apply, hσ, LinearMap.id_apply]
    conv_lhs => rw [hu, pi_eq_sum_univ (σ u), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  -- the dual as a right module
  let D := U →ₗ[S] S
  have hDexp : ∀ φ : D, φ = ∑ i, op (φ (ub i)) • φb i := by
    intro φ
    ext u
    conv_lhs => rw [hexp u]
    simp [map_sum, map_smul, LinearMap.sum_apply, smul_eq_mul]
  have hfin : Module.Finite Sᵐᵒᵖ D := by
    refine ⟨⟨Finset.univ.image φb, ?_⟩⟩
    rw [eq_top_iff]
    intro φ _
    rw [hDexp φ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp
  have hfaith : FaithfulSMul Sᵐᵒᵖ D := by
    refine ⟨fun {s₁ s₂} h => ?_⟩
    obtain ⟨u, hu⟩ := hU
    have hne : ∃ i, φb i u ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu (by rw [hexp u]; simp [hc])
    obtain ⟨i, hi⟩ := hne
    have hk : ∀ r : S, φb i u * r * (unop s₁ - unop s₂) = 0 := by
      intro r
      have := LinearMap.congr_fun (h (op r • φb i)) u
      change φb i u * r * unop s₁ = φb i u * r * unop s₂ at this
      rw [mul_sub, this, sub_self]
    rcases h9 _ _ hk with h0 | h0
    · exact absurd h0 hi
    · exact unop_injective (sub_eq_zero.mp h0)
  obtain ⟨n, F, hF⟩ := hfr D hfin hfaith
  obtain ⟨x, hx⟩ := hF 1
  -- each `ψ_j = F ∘ single j` is evaluation at `w j`
  let ψ : Fin n → D →ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ := fun j => F ∘ₗ LinearMap.single Sᵐᵒᵖ (fun _ => D) j
  set w : Fin n → U := fun j => ∑ i, unop (ψ j (φb i)) • ub i with hw
  have hψ : ∀ j (φ : D), F (Pi.single j φ) = op (φ (w j)) := by
    intro j φ
    change ψ j φ = _
    conv_lhs => rw [hDexp φ]
    rw [map_sum]
    apply unop_injective
    simp only [map_smul, smul_eq_mul, hw, map_sum]
    rw [Finset.unop_sum]
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
  have h1 : ∑ j, x j (w j) = 1 := by
    have : x = ∑ j, Pi.single j (x j) := (Finset.univ_sum_single x).symm
    have h := hx
    rw [this, map_sum] at h
    simp only [hψ] at h
    have := congrArg unop h
    simpa using this
  refine ⟨n, ∑ j, x j ∘ₗ LinearMap.proj j, fun s => ⟨fun j => s • w j, ?_⟩⟩
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, map_smul, smul_eq_mul]
  rw [← Finset.mul_sum, h1, mul_one]

/-- A nonzero finitely generated left ideal of a prime, right FPF, left semihereditary ring is a
generator. -/
theorem exists_surjective_of_ideal (h9 : P_9 S) (hfr : P_79.{u}.right S) (h71 : P_71.left S)
    (I : Ideal S) (hI : I.FG) (h0 : I ≠ ⊥) :
    ∃ (n : ℕ) (f : (Fin n → I) →ₗ[S] S), Function.Surjective f := by
  have : Module.Finite S I := Module.Finite.iff_fg.mpr hI
  have : Module.Projective S I := h71 I hI
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  exact exists_surjective_of_projective h9 hfr I ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩

end Dual

section Bound

variable {R : Type u} [Ring R]

/-- **Faith–Page 1.13B**: in a nontrivial left FPF ring, `R a` contains a nonzero ideal for every
left regular `a` (`a z = 0 ⟹ z = 0`): otherwise `R ⧸ R a` is faithful, hence a generator, but it
has no nonzero maps to `R`. -/
theorem exists_mul_mem_of_leftFPF [Nontrivial R] (h79 : P_79.{u}.left R) {a : R}
    (ha : ∀ z : R, a * z = 0 → z = 0) :
    ∃ t : R, t ≠ 0 ∧ ∀ y : R, ∃ c : R, t * y = c * a := by
  classical
  by_contra hcon
  push Not at hcon
  set L : Submodule R R := Submodule.span R {a}
  have hmemL : ∀ x : R, x ∈ L ↔ ∃ c : R, c * a = x := fun x => by
    simp [L, Submodule.mem_span_singleton, smul_eq_mul]
  have hfin : Module.Finite R (R ⧸ L) := inferInstance
  have hfaith : FaithfulSMul R (R ⧸ L) := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    by_contra hne
    obtain ⟨y, hy⟩ := hcon (r₁ - r₂) (sub_ne_zero.mpr hne)
    have h1 := h (Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul,
      ← sub_mul, hmemL] at h1
    obtain ⟨c, hc⟩ := h1
    exact hy c hc.symm
  obtain ⟨n, f, hf⟩ := h79 (R ⧸ L) hfin hfaith
  have hzero : ∀ g : (R ⧸ L) →ₗ[R] R, g = 0 := by
    intro g
    have hg1 : g (Submodule.Quotient.mk 1) = 0 := by
      apply ha
      rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self a), map_zero]
    refine LinearMap.ext fun m => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L m
    rw [LinearMap.zero_apply, show (Submodule.Quotient.mk y : R ⧸ L) = y • Submodule.Quotient.mk 1 by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one], map_smul, hg1, smul_zero]
  obtain ⟨x, hx⟩ := hf 1
  have : f x = 0 := by
    rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hzero (f ∘ₗ LinearMap.single R (fun _ => R ⧸ L) j)
    exact LinearMap.congr_fun this (x j)
  rw [this] at hx
  exact zero_ne_one hx

end Bound

section LemmaC

variable {S : Type u} [Ring S] [IsNoetherianRing S] [OreSet (nonZeroDivisors S)]

/-- **Conductor lemma.**  In a prime, left Noetherian, left semihereditary ring `S` that is FPF on
the right and left Ore, `S a` contains a nonzero ideal for every regular `a`.

By right FPF, `a S` contains the ideal `B = S t S` (`t ≠ 0`); `B` is a f.g. projective left ideal,
hence a generator (`exists_surjective_of_ideal`): `∑ φₖ(cₖ) = 1` with `cₖ = a rₖ`.  For `b ∈ B`
write `s b = r a` (`s` regular, left Ore); then `y = ∑ φₖ(b rₖ)` has `s y = r`, so `b = y a`. -/
theorem exists_mul_mem_of_regular [Nontrivial S] (h9 : P_9 S) (hfr : P_79.{u}.right S)
    (h71 : P_71.left S) {a : S} (ha : a ∈ nonZeroDivisors S) :
    ∃ t : S, t ≠ 0 ∧ ∀ y : S, ∃ c : S, t * y = c * a := by
  classical
  -- `a S` contains `S t` (right FPF, read in `Sᵐᵒᵖ`)
  obtain ⟨t', ht', hta⟩ := exists_mul_mem_of_leftFPF (R := Sᵐᵒᵖ) hfr (a := op a) (fun z hz => by
    have : z.unop * a = 0 := by simpa using congrArg unop hz
    exact unop_injective ((mem_nonZeroDivisors_iff.mp ha).2 _ this))
  set t := unop t'
  have ht0 : t ≠ 0 := fun h => ht' (unop_injective h)
  have hat : ∀ y : S, ∃ c : S, y * t = a * c := fun y => by
    obtain ⟨c, hc⟩ := hta (op y)
    exact ⟨unop c, by simpa using congrArg unop hc⟩
  set G : Set S := {x | ∃ p q : S, x = p * t * q}
  set B : Ideal S := Ideal.span G
  have hBa : ∀ x ∈ B, ∀ s : S, ∃ c : S, s * x = a * c := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, q, rfl⟩ := hx
      intro s
      obtain ⟨c, hc⟩ := hat (s * p)
      exact ⟨c * q, by rw [← mul_assoc, ← mul_assoc, hc, mul_assoc]⟩
    | zero => exact fun s => ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro s
      obtain ⟨c, hc⟩ := hx s
      obtain ⟨d, hd⟩ := hy s
      exact ⟨c + d, by rw [mul_add, mul_add, hc, hd]⟩
    | smul r x _ hx =>
      intro s
      obtain ⟨c, hc⟩ := hx (s * r)
      exact ⟨c, by rw [smul_eq_mul, ← mul_assoc, hc]⟩
  have hBr : ∀ x ∈ B, ∀ r : S, x * r ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, q, rfl⟩ := hx
      exact fun r => Submodule.subset_span ⟨p, q * r, by rw [mul_assoc]⟩
    | zero => exact fun r => by simp
    | add x y _ _ hx hy => exact fun r => by rw [add_mul]; exact B.add_mem (hx r) (hy r)
    | smul s x _ hx => exact fun r => by rw [smul_eq_mul, mul_assoc]; exact B.mul_mem_left s (hx r)
  have htB : ∀ y, t * y ∈ B := fun y => Submodule.subset_span ⟨1, y, by rw [one_mul]⟩
  have hB0 : B ≠ ⊥ := fun h => ht0 (by
    have := htB 1
    rw [h, Submodule.mem_bot, mul_one] at this
    exact this)
  obtain ⟨n, f, hf⟩ :=
    exists_surjective_of_ideal h9 hfr h71 B (IsNoetherian.noetherian B) hB0
  obtain ⟨x, hx⟩ := hf 1
  choose r hr using fun k => hBa (x k).val (x k).property 1
  have hsum : ∑ k, f (Pi.single k (x k)) = 1 := by
    rw [← map_sum, Finset.univ_sum_single x, hx]
  -- every `b ∈ B` lies in `S a`
  have hBSa : ∀ b ∈ B, ∃ y : S, b = y * a := by
    intro b hb
    let s₀ : nonZeroDivisors S := ⟨a, ha⟩
    have hore := ore_eq b s₀
    set s := (oreDenom b s₀ : S)
    set r' := oreNum b s₀
    let y := ∑ k, f (Pi.single k ⟨b * r k, hBr b hb _⟩)
    have hsy : s * y = r' := by
      have : ∀ k, s • (⟨b * r k, hBr b hb _⟩ : B) = r' • x k := fun k => by
        apply Subtype.ext
        change s * (b * r k) = r' * (x k : S)
        rw [← mul_assoc, hore, mul_assoc, ← hr k, one_mul]
      calc s * y = ∑ k, f (Pi.single k (s • (⟨b * r k, hBr b hb _⟩ : B))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Pi.single_smul, map_smul, smul_eq_mul]
        _ = r' * ∑ k, f (Pi.single k (x k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [this k, Pi.single_smul, map_smul, smul_eq_mul]
        _ = r' := by rw [hsum, mul_one]
    refine ⟨y, ?_⟩
    have hs : s ∈ nonZeroDivisors S := (oreDenom b s₀).property
    have h0 : s * (b - y * a) = 0 := by
      rw [mul_sub, hore, ← mul_assoc, hsy]
      exact sub_self _
    exact (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 _ h0))
  refine ⟨t, ht0, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hBSa _ (htB y)
  exact ⟨c, hc⟩

end LemmaC

section Criterion

variable {S : Type u} [Ring S] [OreSet (nonZeroDivisors S)]

open GoldieQuotient

/-- **A left FPF criterion for prime rings** (the "if" half of Faith–Page, *FPF Ring Theory*,
Thm 4.7, left-handed).  Let `S` be a nontrivial prime ring with a semisimple classical left
quotient ring `Q`, satisfying the right Ore condition, left bounded (`S a` contains a nonzero
ideal `t S`-wise for every regular `a`), and in which every nonzero f.g. left ideal is a
generator.  Then `S` is left FPF.

A f.g. faithful `M = Sᵏ ⧸ N` has a generator `g i₀` that no regular element kills (boundedness and
primeness); so `e i₀ ∉ Q N` and, `Q` being semisimple, a `Q`-linear `f : Qᵏ → Q` kills `Q N` but
not `e i₀`.  Clearing right denominators gives a nonzero `Λ : M → S`, whose image is a nonzero
f.g. left ideal, hence a generator. -/
theorem P_79_left_of_criterion [Nontrivial S] (h9 : P_9 S)
    [IsSemisimpleRing (OreLocalization (nonZeroDivisors S) S)]
    (hRO : ∀ (r : S) {s : S}, s ∈ nonZeroDivisors S →
      ∃ u ∈ nonZeroDivisors S, ∃ v : S, r * u = s * v)
    (hbdd : ∀ a ∈ nonZeroDivisors S, ∃ t : S, t ≠ 0 ∧ ∀ y : S, ∃ c : S, t * y = c * a)
    (hgen : ∀ I : Ideal S, I.FG → I ≠ ⊥ →
      ∃ (n : ℕ) (f : (Fin n → I) →ₗ[S] S), Function.Surjective f) :
    P_79.{u}.left S := by
  classical
  intro M _ _ hfin hfaith
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := S) (M := M)
  -- Step 1: a generator that no regular element kills
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ c ∈ nonZeroDivisors S, c • g i₀ = 0 → False := by
    by_contra hcon
    push Not at hcon
    choose c hc hcg using hcon
    choose t ht0 ht using fun i => hbdd (c i) (hc i)
    have hkill : ∀ i y, (t i * y) • g i = 0 := fun i y => by
      obtain ⟨d, hd⟩ := ht i y
      rw [hd, mul_smul, (hcg i).1, smul_zero]
    have hT : ∀ T : Finset (Fin k), ∃ z : S, z ≠ 0 ∧ ∀ i ∈ T, ∀ y, (z * y) • g i = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, by simp⟩
      | insert j T _ ih =>
        obtain ⟨z, hz0, hz⟩ := ih
        obtain ⟨r, hr⟩ : ∃ r, z * r * t j ≠ 0 := by
          by_contra hc'
          push Not at hc'
          rcases h9 _ _ hc' with h | h
          · exact hz0 h
          · exact ht0 j h
        refine ⟨z * r * t j, hr, fun i hi y => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [mul_assoc, mul_smul, hkill, smul_zero]
        · rw [mul_assoc, mul_assoc, hz i hi]
    obtain ⟨z, hz0, hz⟩ := hT Finset.univ
    apply hz0
    refine (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_).trans rfl
    have hm : m ∈ Submodule.span S (Set.range g) := hg ▸ Submodule.mem_top
    have key : ∀ m ∈ Submodule.span S (Set.range g), ∀ y, (z * y) • m = 0 := by
      intro m hm
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hz i (Finset.mem_univ i)
      | zero => exact fun y => smul_zero _
      | add x x' _ _ hx hx' => exact fun y => by rw [smul_add, hx, hx', add_zero]
      | smul r x _ hx => exact fun y => by rw [← mul_smul, mul_assoc, hx]
    rw [zero_smul, ← mul_one z]
    exact key m hm 1
  -- Step 2: `e i₀ ∉ Q N`
  set lc : (Fin k → S) →ₗ[S] M := Fintype.linearCombination S g with hlcdef
  have hlc : ∀ c, lc c = ∑ i, c i • g i := fun c => Fintype.linearCombination_apply S g c
  set Q := OreLocalization (nonZeroDivisors S) S
  set W : Submodule Q (Fin k → Q) :=
    Submodule.span Q (Set.range fun c : LinearMap.ker lc => fun i => ι (c.val i))
  have hP : ∀ w ∈ W, ∃ a ∈ nonZeroDivisors S, ∃ c ∈ LinearMap.ker lc,
      ∀ i, ι a * w i = ι (c i) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨1, Submonoid.one_mem _, c.val, c.property, fun i => by rw [map_one, one_mul]⟩
    | zero => exact ⟨1, Submonoid.one_mem _, 0, Submodule.zero_mem _, fun i => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, ha₁, c₁, hc₁, h₁⟩ := hx
      obtain ⟨a₂, ha₂, c₂, hc₂, h₂⟩ := hy
      let s₂ : nonZeroDivisors S := ⟨a₂, ha₂⟩
      have huv : (oreDenom a₁ s₂ : S) * a₁ = oreNum a₁ s₂ * a₂ := ore_eq a₁ s₂
      refine ⟨(oreDenom a₁ s₂ : S) * a₁, Submonoid.mul_mem _ (oreDenom a₁ s₂).property ha₁,
        (oreDenom a₁ s₂ : S) • c₁ + oreNum a₁ s₂ • c₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hc₁) (Submodule.smul_mem _ _ hc₂),
        fun i => ?_⟩
      rw [Pi.add_apply, mul_add]
      nth_rewrite 2 [huv]
      rw [map_mul, map_mul, mul_assoc, mul_assoc, h₁, h₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    | smul d x _ hx =>
      obtain ⟨a, ha, c, hc, h⟩ := hx
      obtain ⟨u, hu⟩ := isUnit_ι (B := S) ⟨a, ha⟩
      obtain ⟨r, s, hsd⟩ := exists_mul_eq (B := S) (d * ↑u⁻¹)
      refine ⟨s, s.property, r • c, Submodule.smul_mem _ _ hc, fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      calc ι (s : S) * (d * x i) = ι (s : S) * (d * ↑u⁻¹) * (ι a * x i) := by
            rw [← hu, mul_assoc (ι (s : S)), mul_assoc d, ← mul_assoc (↑u⁻¹ : Q),
              Units.inv_mul, one_mul]
        _ = ι r * ι (c i) := by rw [hsd, h i]
  have hnot : (Pi.single i₀ (1 : Q) : Fin k → Q) ∉ W := by
    intro hmem
    obtain ⟨a, ha, c, hc, h⟩ := hP _ hmem
    have hci : ∀ i, c i = if i = i₀ then a else 0 := by
      intro i
      apply ι_injective (B := S)
      rw [← h i]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hlcc : lc c = a • g i₀ := by
      rw [hlc]
      simp [hci]
    rw [LinearMap.mem_ker, hlcc] at hc
    exact hi₀ a ha hc
  -- Step 3: a `Q`-linear functional killing `W` but not `e i₀`
  obtain ⟨f, hf0, hWf⟩ : ∃ f : (Fin k → Q) →ₗ[Q] Q,
      f (Pi.single i₀ 1) ≠ 0 ∧ W ≤ LinearMap.ker f := by
    obtain ⟨C, hC⟩ := exists_isCompl W
    set p := Submodule.projectionOnto C W hC.symm
    have hp : p (Pi.single i₀ 1) ≠ 0 := by
      intro h0
      apply hnot
      rw [← Submodule.ker_projectionOnto hC.symm]
      exact h0
    obtain ⟨j, hj⟩ : ∃ j, (p (Pi.single i₀ 1) : Fin k → Q) j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hp (Subtype.ext (funext hc))
    refine ⟨LinearMap.proj j ∘ₗ C.subtype ∘ₗ p, hj, fun w hw => ?_⟩
    have : p w = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
      exact hw
    simp [this]
  set cv : Fin k → Q := fun j => f (Pi.single j 1) with hcv
  have hfv : ∀ v : Fin k → Q, f v = ∑ j, v j * cv j := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, cv]
  -- Step 4: a common right denominator (right Ore)
  have hden : ∀ T : Finset (Fin k), ∃ d ∈ nonZeroDivisors S,
      ∀ j ∈ T, ∃ a : S, cv j * ι d = ι a := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, Submonoid.one_mem _, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j T hj ih =>
      obtain ⟨d, hd0, hd⟩ := ih
      obtain ⟨r, s, hsc⟩ := exists_mul_eq (B := S) (cv j * ι d)
      obtain ⟨e, he, r', hre⟩ := hRO r s.property
      refine ⟨d * e, Submonoid.mul_mem _ hd0 he, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with hjj | hj'
      · rw [hjj]
        refine ⟨r', (isUnit_ι (B := S) s).mul_left_cancel ?_⟩
        calc ι (s : S) * (cv j * ι (d * e)) = ι (s : S) * (cv j * ι d) * ι e := by
              rw [map_mul]; simp only [mul_assoc]
          _ = ι (s : S) * ι r' := by rw [hsc, ← map_mul, hre, map_mul]
      · obtain ⟨a, ha⟩ := hd j' hj'
        exact ⟨a * e, by rw [map_mul ι d e, ← mul_assoc, ha, ← map_mul]⟩
  obtain ⟨d, hd0, hd⟩ := hden Finset.univ
  choose a ha using fun j => hd j (Finset.mem_univ j)
  have ha₀ : a i₀ ≠ 0 := by
    intro h0
    apply hf0
    change cv i₀ = 0
    have := ha i₀
    rw [h0, map_zero] at this
    exact ((isUnit_ι (B := S) ⟨d, hd0⟩).mul_left_eq_zero).mp this
  set Ψ : (Fin k → S) →ₗ[S] S := Fintype.linearCombination S a
  have hker : LinearMap.ker lc ≤ LinearMap.ker Ψ := by
    intro c hc
    have hW : (fun i => ι (c i)) ∈ W := Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    have h0 : f (fun i => ι (c i)) = 0 := hWf hW
    rw [hfv] at h0
    have h1 : (∑ j, ι (c j) * cv j) * ι d = ι (∑ j, c j * a j) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ha j, map_mul]
    rw [h0, zero_mul] at h1
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    apply ι_injective (B := S)
    rw [map_zero, h1]
    simp only [smul_eq_mul]
  have hsurj : Function.Surjective lc := by
    rw [← LinearMap.range_eq_top, hlcdef, Fintype.range_linearCombination]
    exact hg
  set Λ : M →ₗ[S] S := (LinearMap.ker lc).liftQ Ψ hker ∘ₗ
    (lc.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hΛ : Λ (g i₀) = a i₀ := by
    have hgj : g i₀ = lc (Pi.single i₀ 1) := by
      rw [hlc, Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, one_smul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [Λ, LinearMap.comp_apply, hgj, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, smul_eq_mul, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- Step 5: the image of `Λ` is a nonzero f.g. left ideal, hence a generator
  have hfg : (LinearMap.range Λ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map Λ
  have hne : LinearMap.range Λ ≠ ⊥ := by
    intro h
    have : a i₀ ∈ LinearMap.range Λ := ⟨g i₀, hΛ⟩
    rw [h, Submodule.mem_bot] at this
    exact ha₀ this
  obtain ⟨n, F, hF⟩ := hgen (LinearMap.range Λ) hfg hne
  refine ⟨n, F ∘ₗ LinearMap.pi fun j => Λ.rangeRestrict ∘ₗ LinearMap.proj j, fun r => ?_⟩
  obtain ⟨y, hy⟩ := hF r
  choose m hm using fun j => LinearMap.surjective_rangeRestrict Λ (y j)
  refine ⟨m, ?_⟩
  simp only [LinearMap.comp_apply]
  convert hy using 2
  funext j
  rw [← hm j]
  rfl

end Criterion

section Assembly

variable {S : Type u} [Ring S]

/-- **Small's theorem, Noetherian form**: a left Noetherian, right semihereditary ring is left
semihereditary (every matrix ring over it has finite uniform dimension, hence is orthogonally
finite). -/
theorem P_71_left_of_P_71_right_of_P_64_left (hN : P_64.left S) (h71r : P_71.right S) :
    P_71.left S := by
  have : IsNoetherianRing S := hN
  exact isLeftSemihereditaryRing_of_op_of_orthogonallyFinite h71r fun n =>
    orthogonallyFinite_matrix_of_hasFiniteUniformDimension
      (hasFiniteUniformDimension_of_wellFoundedGT inferInstance) n

/-- **The prime case** (left-handed reading of the rule): a prime, left Noetherian ring that is FPF
and semihereditary on the right is left FPF. -/
theorem P_79_left_of_prime (h9 : P_9 S) (hN : P_64.left S) (hfr : P_79.{u}.right S)
    (h71r : P_71.right S) : P_79.{u}.left S := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro M _ _ _ _
    exact ⟨0, 0, fun r => ⟨0, Subsingleton.elim _ _⟩⟩
  have : IsNoetherianRing S := hN
  have hsemi : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0 := fun a ha =>
    (h9 a a ha).elim id id
  have h11 : P_11 S := hsemi
  let : OreSet (nonZeroDivisors S) := GoldieQuotient.oreSet hsemi
  have : IsSemisimpleRing (OreLocalization (nonZeroDivisors S) S) :=
    GoldieQuotient.isSemisimpleRing hsemi
  have h71 : P_71.left S := P_71_left_of_P_71_right_of_P_64_left hN h71r
  -- right Goldie, hence right Ore (Faith–Page 3.16B via `FPFGoldie`)
  have h9' : P_9 Sᵐᵒᵖ := P_9.symmetric h9
  have hcf : FPFGoldie.NoInfCentralOrth Sᵐᵒᵖ := by
    rintro ⟨e, -, hc, h0, horth⟩
    rcases h9' (e 0) (e 1) (fun r => by rw [mul_assoc, ← hc 1 r, ← mul_assoc,
      horth 0 1 (by decide), zero_mul]) with h | h
    · exact h0 0 h
    · exact h0 1 h
  have h86 : P_86.left Sᵐᵒᵖ :=
    (FPFGoldie.P_86_left_and_right_of_fpf (P_11.symmetric h11) hfr hcf).1
  have hRO : ∀ (r : S) {s : S}, s ∈ nonZeroDivisors S →
      ∃ u ∈ nonZeroDivisors S, ∃ v : S, r * u = s * v := by
    intro r s hs
    obtain ⟨u, v, h⟩ := Goldie.exists_ore (R := Sᵐᵒᵖ) (P_11.symmetric h11) h86.2 h86.1 (op r)
      ⟨op s, DartLean.OreCentralMultiple.op_mem_nonZeroDivisors hs⟩
    refine ⟨unop (u : Sᵐᵒᵖ), DartLean.OreCentralMultiple.unop_mem_nonZeroDivisors u.property, unop v, ?_⟩
    simpa using congrArg unop h
  exact P_79_left_of_criterion h9 hRO
    (fun a ha => exists_mul_mem_of_regular h9 hfr h71 ha)
    (exists_surjective_of_ideal h9 hfr h71)

/-- **The semiprime case**: reduce to the prime blocks (Faith–Page 3.4(1)). -/
theorem P_79_left_of_semiprime (h11 : P_11 S) (hN : P_64.left S) (hfr : P_79.{u}.right S)
    (h71r : P_71.right S) : P_79.{u}.left S := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro M _ _ _ _
    exact ⟨0, 0, fun r => ⟨0, Subsingleton.elim _ _⟩⟩
  have : IsNoetherianRing S := hN
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    FPFNoetherianSemiprime.exists_blocks_le (1 : S) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : S)) :=
    { idem := fun i => (hs1 i i.property).1.1
      ortho := fun i j hij => hs2 i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hs3 }
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hs, Finset.sum_empty] at hs3
    exact zero_ne_one hs3
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  have hcorner : ∀ i : s, P_79.left (hco.idem i).Corner := fun i => by
    have hb := (hs1 i i.property).1
    have hic := hb.2.1
    have he := hco.idem i
    have h38 := FPFNoetherianSemiprime.P_38_corner he hic hb.2.2.2
    have hcr := FPFNoetherianSemiprime.P_79_right_corner he hic hfr
    have hnl := MP_7_P_64 he hN
    have h71c : P_71.right he.Corner :=
      P_71.well_defined (opCornerEquiv' he (DartLean.RingRelationMeta.idemOp he)).symm
        (MP_7_P_71 (DartLean.RingRelationMeta.idemOp he) h71r)
    have hsp := MP_7_P_11 he h11
    have h9 : P_9 he.Corner := (SymmetricRingProperty.symmetric_iff _ P_9).mpr
      (FPFGoldie.P_9_of_fpf_of_P_38 (P_11.symmetric hsp) hcr (P_38.symmetric h38))
    exact P_79_left_of_prime h9 hnl hcr h71c
  exact P_79.well_defined Φ.symm (MP_5_P_79 _ hcorner)

end Assembly

end FPFSHNoeth

end DartLean
