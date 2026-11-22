module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000138` — a Nagata normal local domain that is not quasi-excellent

DART: *"See Example 2.5 of Nishimura, Jun-Ichi. 'A few examples of local rings, I.' Kyoto
Journal of Mathematics 52.1 (2012): 51-87. page 64, using the option `F(Z₁,Z₂) = Z₁Z₂`"* — that
is **Example 2.5**, run through the §1 machine with `K₀ = ℚ`, `n = 3`, `F(Z₁,Z₂) = Z₁Z₂`.

## The construction (Nishimura §1.0–§1.3)

* `S = ℚ[{a_{ik}}³_{i=1, k ∈ ℕ}][z₁,z₂,z₃]` with the filtration `S_k = ℚ[a_{i1},…,a_{ik}][z]`
  and `N = (z₁,z₂,z₃)S`;  `R = S_N`,  `K = Frac ℚ[{a_{ik}}]`,  `Q(R) = Frac S`;
* `P = N ∖ {0}` (legitimate because `R` is countable, so `P` already meets every nonzero prime),
  with **Heitmann's numbering** `ρ : ℕ ↠ P` satisfying `p₁ = z₁+z₂+z₃` and `p_k ∈ S_{k-2}`
  (`exists_numbering_138`);
* `ε_k = ν_k = k`,  `q_k = p₁⋯p_k`,  `z_{ik} = z_i + Σ_{l ≤ k} a_{il} q_l^{ε_l}`,
  `α_k = F(z_{1k}, z_{2k}) / q_k^{ν_k} ∈ Q(R)`;
* `B = ⋃_k R[α_k] ⊆ Q(R)`,  `M = (z₁,z₂,z₃)B`,  and finally `A = B_M`.

Nishimura's Theorem 1.4 then gives `Â ≅ K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)` with
`ζ_i = z_i + Σ_{k} a_{ik}q_k^{ε_k}`; since `Sing(Â) = V(ζ₁,ζ₂)`, `Reg(A) = Spec(A) ∖ {𝔪}`, so `A`
is a two-dimensional normal Nagata local domain that is **not** analytically normal (indeed `Â`
is reduced but not a domain), hence not quasi-excellent.

## Indexing convention used here

Everything is shifted to be `0`-based: `p_138 k`, `q_138 k` and `alpha_138 k` are Nishimura's
`p_{k+1}`, `q_{k+1}` and `α_{k+1}`, while `zz_138 i k` is his `z_{ik}` on the nose
(`zz_138 i 0 = z_i`) and `Sk_138 k` is his `S_k`.  So the numbering condition `p_k ∈ S_{k-2}`
reads `p_138 k ∈ Sk_138 (k-1)`.

## Layout

This file is the construction proper (everything through `M = (z₁,z₂,z₃)B`).
`MaximalIdeal.lean` proves Nishimura's **Lemma 1.3** (`M_138_isMaximal`);
`Def.lean` then defines `R_138 = B_M` and records DART's data.  `Dimension.lean` proves
`R_138_krullDim_eq : ringKrullDim R_138 = 2` (the dimension half of Nishimura's Theorem 1.4),
from `Zeta.lean` (upper bound) and `PrimeChain.lean` (lower bound).
`PROP_000001`/`PROP_000008`/`PROP_000023`/`PROP_000065` are in `P_1.lean`/`P_8.lean`/
`P_23.lean`/`P_65.lean`.

The section on Nishimura's (1.1.1) below gives a short substitution proof that there is a prime
of `S` containing `z_{1(k+1)}, z_{2(k+1)}` and avoiding `q_{k+1}` — the place where Heitmann's
numbering condition does its work.  It is *not* used by `MaximalIdeal.lean`, which reaches
Lemma 1.3 by a different (and cheaper) route; see that file's header. -/

/-- Variables: `Sum.inl (i, k)` is Nishimura's `a_{i,k+1}`, `Sum.inr i` is `z_{i+1}`. -/
abbrev Var_138 : Type := (Fin 3 × ℕ) ⊕ Fin 3

/-- `S = ℚ[{a_{ik}}, z₁, z₂, z₃]`. -/
abbrev S_138 : Type := MvPolynomial Var_138 ℚ

/-- `Q(R) = K(z₁,z₂,z₃) = Frac S`. -/
abbrev L_138 : Type := FractionRing S_138

/-- `z_{i+1} ∈ S`. -/
noncomputable def za_138 (i : Fin 3) : S_138 := X (Sum.inr i)

/-- `a_{i+1,k+1} ∈ S`. -/
noncomputable def aa_138 (i : Fin 3) (k : ℕ) : S_138 := X (Sum.inl (i, k))

instance : Countable S_138 :=
  Countable.of_equiv ((Var_138 →₀ ℕ) →₀ ℚ) AddMonoidAlgebra.coeffEquiv.symm

/-! ### The filtration `S_k` -/

/-- The variables allowed in `S_k`: all `z`'s and `a_{i,1}, …, a_{i,k}`. -/
def Vars_138 (k : ℕ) : Set Var_138 := {v | ∀ ij : Fin 3 × ℕ, v = Sum.inl ij → ij.2 < k}

theorem Vars_138_mono {k l : ℕ} (h : k ≤ l) : Vars_138 k ⊆ Vars_138 l :=
  fun _ hv ij hij => lt_of_lt_of_le (hv ij hij) h

/-- `S_k = ℚ[a_{i,1},…,a_{i,k}][z₁,z₂,z₃]`, as a subalgebra of `S`. -/
noncomputable def Sk_138 (k : ℕ) : Subalgebra ℚ S_138 := supported ℚ (Vars_138 k)

theorem Sk_138_mono {k l : ℕ} (h : k ≤ l) : Sk_138 k ≤ Sk_138 l :=
  supported_mono (Vars_138_mono h)

theorem za_138_mem_Sk (i : Fin 3) (k : ℕ) : za_138 i ∈ Sk_138 k := by
  refine (mem_supported ..).2 ?_
  intro v hv
  simp only [za_138, vars_X, Finset.coe_singleton, Set.mem_singleton_iff] at hv
  subst hv
  intro ij hij
  exact absurd hij (by simp)

/-- Every polynomial lies in some `S_k`: it involves only finitely many `a`'s. -/
theorem exists_mem_Sk_138 (s : S_138) : ∃ k, s ∈ Sk_138 k := by
  classical
  refine ⟨(s.vars.image (Sum.elim (fun ij : Fin 3 × ℕ => ij.2 + 1) (fun _ : Fin 3 => 0))).sup id, ?_⟩
  refine (mem_supported ..).2 ?_
  intro v hv ij hij
  have : (Sum.elim (fun ij : Fin 3 × ℕ => ij.2 + 1) (fun _ : Fin 3 => 0)) v ≤
      (s.vars.image (Sum.elim (fun ij : Fin 3 × ℕ => ij.2 + 1) (fun _ : Fin 3 => 0))).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hv)
  subst hij
  simpa using this

/-! ### The prime `N = (z₁,z₂,z₃)S` -/

/-- Setting `z₁ = z₂ = z₃ = 0`: `S ↠ ℚ[{a_{ik}}]`. -/
noncomputable def evalZ_138 : S_138 →ₐ[ℚ] MvPolynomial (Fin 3 × ℕ) ℚ :=
  aeval (Sum.elim X (fun _ => 0))

@[simp] theorem evalZ_138_inl (ij : Fin 3 × ℕ) : evalZ_138 (X (Sum.inl ij)) = X ij := by
  simp [evalZ_138]

@[simp] theorem evalZ_138_inr (i : Fin 3) : evalZ_138 (X (Sum.inr i)) = 0 := by
  simp [evalZ_138]

/-- `N = (z₁,z₂,z₃)S`, defined as the kernel of `evalZ`; `N_138_eq_span` identifies it with
the ideal generated by the `z`'s. -/
noncomputable def N_138 : Ideal S_138 := RingHom.ker (evalZ_138 : S_138 →+* MvPolynomial (Fin 3 × ℕ) ℚ)

instance N_138_isPrime : N_138.IsPrime :=
  RingHom.ker_isPrime (evalZ_138 : S_138 →+* MvPolynomial (Fin 3 × ℕ) ℚ)

theorem za_138_mem_N (i : Fin 3) : za_138 i ∈ N_138 := by
  simp [N_138, RingHom.mem_ker, za_138]

/-- The section `ℚ[{a_{ik}}] → S` of `evalZ`. -/
noncomputable def sectZ_138 : MvPolynomial (Fin 3 × ℕ) ℚ →ₐ[ℚ] S_138 :=
  aeval (fun ij => X (Sum.inl ij))

theorem sub_sectZ_mem_span_138 (s : S_138) :
    s - sectZ_138 (evalZ_138 s) ∈ Ideal.span (Set.range za_138) := by
  induction s using MvPolynomial.induction_on with
  | C a => simp [sectZ_138, evalZ_138]
  | add f g hf hg =>
      have := Ideal.add_mem _ hf hg
      convert this using 1
      simp only [map_add]
      ring
  | mul_X f v hf =>
      cases v with
      | inl ij =>
          have : f * X (Sum.inl ij) - sectZ_138 (evalZ_138 (f * X (Sum.inl ij)))
              = (f - sectZ_138 (evalZ_138 f)) * X (Sum.inl ij) := by
            simp only [map_mul, evalZ_138_inl]
            simp [sectZ_138, sub_mul]
          rw [this]
          exact Ideal.mul_mem_right _ _ hf
      | inr i =>
          have : f * X (Sum.inr i) - sectZ_138 (evalZ_138 (f * X (Sum.inr i)))
              = f * za_138 i := by
            simp [map_mul, evalZ_138_inr, za_138]
          rw [this]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem N_138_eq_span : N_138 = Ideal.span (Set.range za_138) := by
  refine le_antisymm (fun s hs => ?_) (Ideal.span_le.2 ?_)
  · have h := sub_sectZ_mem_span_138 s
    have hz : evalZ_138 s = 0 := hs
    rw [hz] at h
    simpa using h
  · rintro _ ⟨i, rfl⟩
    exact za_138_mem_N i

/-! ### The set `P` and Heitmann's numbering -/

/-- Nishimura's `p₁ = z₁ + z₂ + z₃`. -/
noncomputable def p1_138 : S_138 := za_138 0 + za_138 1 + za_138 2

/-- `P = N ∖ {0}`; `R` is countable, so all of `N ∖ {0}` may be taken (Nishimura §1.0.1). -/
def Pset_138 : Set S_138 := {s | s ∈ N_138 ∧ s ≠ 0}

theorem p1_138_ne_zero : p1_138 ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff (Finsupp.single (Sum.inr (0 : Fin 3)) 1)) h
  simp [p1_138, za_138, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this

theorem p1_138_mem_Pset : p1_138 ∈ Pset_138 :=
  ⟨by simpa [p1_138] using
      Ideal.add_mem _ (Ideal.add_mem _ (za_138_mem_N 0) (za_138_mem_N 1)) (za_138_mem_N 2),
   p1_138_ne_zero⟩

theorem p1_138_mem_Sk (k : ℕ) : p1_138 ∈ Sk_138 k :=
  Subalgebra.add_mem _ (Subalgebra.add_mem _ (za_138_mem_Sk 0 k) (za_138_mem_Sk 1 k))
    (za_138_mem_Sk 2 k)

/-- **Heitmann's numbering** (Nishimura §1.0, (1.0.2)): a surjective numbering `ℕ ↠ P` with
`p₁ = z₁+z₂+z₃` and `p_k ∈ S_{k-2}`.  Here `p_138 k` is Nishimura's `p_{k+1}`, so the condition
reads `p_138 k ∈ S_{k-1}`.

The proof is the standard "slow down a countable enumeration" argument: `P` is countable
(`S` is), each of its elements lies in some `S_m` (`exists_mem_Sk_138`), and `Nat.pair` supplies
an enumeration of `ℕ` hitting every index arbitrarily late. -/
theorem exists_numbering_138 :
    ∃ p : ℕ → S_138,
      p 0 = p1_138 ∧
      (∀ k, p k ∈ Pset_138) ∧
      (∀ k, p k ∈ Sk_138 (k - 1)) ∧
      (∀ s ∈ Pset_138, ∃ k, p k = s) := by
  classical
  obtain ⟨e, he⟩ := (Set.to_countable Pset_138).exists_eq_range ⟨p1_138, p1_138_mem_Pset⟩
  have hmem : ∀ n, e n ∈ Pset_138 := fun n => he ▸ Set.mem_range_self n
  refine ⟨fun k => if k = 0 then p1_138 else
    if e (Nat.unpair k).1 ∈ Sk_138 (k - 1) then e (Nat.unpair k).1 else p1_138, by simp, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = 0
    · simpa [hk] using p1_138_mem_Pset
    · simp only [hk, ite_false]
      split
      · exact hmem _
      · exact p1_138_mem_Pset
  · intro k
    by_cases hk : k = 0
    · simpa [hk] using p1_138_mem_Sk 0
    · simp only [hk, ite_false]
      split
      · assumption
      · exact p1_138_mem_Sk _
  · intro s hs
    have : s ∈ Set.range e := he ▸ hs
    obtain ⟨n, rfl⟩ := this
    obtain ⟨m, hm⟩ := exists_mem_Sk_138 (e n)
    refine ⟨Nat.pair n (m + 1), ?_⟩
    have hge : m + 1 ≤ Nat.pair n (m + 1) := Nat.right_le_pair n (m + 1)
    have hk0 : Nat.pair n (m + 1) ≠ 0 := by omega
    have hun : (Nat.unpair (Nat.pair n (m + 1))).1 = n := by simp
    have hle : m ≤ Nat.pair n (m + 1) - 1 := by omega
    have hmem' : e n ∈ Sk_138 (Nat.pair n (m + 1) - 1) := Sk_138_mono hle hm
    simp only [hk0, ite_false, hun, hmem', ite_true]

/-- Nishimura's `p_{k+1}`. -/
noncomputable def p_138 : ℕ → S_138 := exists_numbering_138.choose

theorem p_138_zero : p_138 0 = p1_138 := exists_numbering_138.choose_spec.1
theorem p_138_mem_Pset (k : ℕ) : p_138 k ∈ Pset_138 := exists_numbering_138.choose_spec.2.1 k
theorem p_138_mem_Sk (k : ℕ) : p_138 k ∈ Sk_138 (k - 1) := exists_numbering_138.choose_spec.2.2.1 k
theorem p_138_surjective : ∀ s ∈ Pset_138, ∃ k, p_138 k = s :=
  exists_numbering_138.choose_spec.2.2.2

theorem p_138_ne_zero (k : ℕ) : p_138 k ≠ 0 := (p_138_mem_Pset k).2
theorem p_138_mem_N (k : ℕ) : p_138 k ∈ N_138 := (p_138_mem_Pset k).1

/-! ### `q_k`, `z_{ik}`, `α_k` -/

/-- `q_{k+1} = p₁ ⋯ p_{k+1}` (Nishimura (1.0.5)). -/
noncomputable def q_138 (k : ℕ) : S_138 := ∏ j ∈ Finset.range (k + 1), p_138 j

theorem q_138_ne_zero (k : ℕ) : q_138 k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => p_138_ne_zero j

/-- `z_{ik} = z_i + a_{i1}q₁^{ε₁} + ⋯ + a_{ik}q_k^{ε_k}` with `ε_k = k` (Nishimura (1.0.6));
`z_{i0} = z_i`. -/
noncomputable def zz_138 (i : Fin 3) (k : ℕ) : S_138 :=
  za_138 i + ∑ j ∈ Finset.range k, aa_138 i j * (q_138 j) ^ (j + 1)

@[simp] theorem zz_138_zero (i : Fin 3) : zz_138 i 0 = za_138 i := by simp [zz_138]

/-- Nishimura's `F(Z₁,Z₂) = Z₁Z₂` (Example 2.5, `K₀ = ℚ`, `n = 3`). -/
noncomputable def F_138 (u v : S_138) : S_138 := u * v

/-- `α_k = F(z_{1k}, z_{2k}) / q_k^{ν_k}` with `ν_k = k` (Nishimura (1.2.1)); indexed so that
`alpha_138 k` is Nishimura's `α_{k+1}`. -/
noncomputable def alpha_138 (k : ℕ) : L_138 :=
  algebraMap S_138 L_138 (F_138 (zz_138 0 (k + 1)) (zz_138 1 (k + 1))) /
    (algebraMap S_138 L_138 (q_138 k)) ^ (k + 1)

/-! ### `R`, `B`, `M` -/

theorem primeCompl_le_138 : N_138.primeCompl ≤ nonZeroDivisors S_138 :=
  N_138.primeCompl_le_nonZeroDivisors

/-- `R = S_N = K[z₁,z₂,z₃]_{(z₁,z₂,z₃)}`, realized inside `Q(R) = Frac S`. -/
noncomputable def Rsub_138 : Subalgebra S_138 L_138 :=
  Localization.subalgebra.ofField L_138 N_138.primeCompl primeCompl_le_138

/-- `B = ⋃_k R[α_k] ⊆ Q(R)` (Nishimura (1.2.3)).  Since `R[α_k] ⊆ R[α_{k+1}]` this increasing
union is exactly the subring of `Q(R)` generated by `R` together with all the `α_k`. -/
noncomputable def Bsub_138 : Subring L_138 :=
  Subring.closure ((Rsub_138 : Set L_138) ∪ Set.range alpha_138)

theorem Rsub_le_Bsub_138 : (Rsub_138 : Set L_138) ⊆ (Bsub_138 : Set L_138) :=
  fun _ hx => Subring.subset_closure (Or.inl hx)

theorem alpha_mem_Bsub_138 (k : ℕ) : alpha_138 k ∈ Bsub_138 :=
  Subring.subset_closure (Or.inr ⟨k, rfl⟩)

theorem algebraMap_mem_Bsub_138 (s : S_138) : algebraMap S_138 L_138 s ∈ Bsub_138 :=
  Rsub_le_Bsub_138 (Rsub_138.algebraMap_mem s)

/-- `z_i`, as an element of `B`. -/
noncomputable def zB_138 (i : Fin 3) : Bsub_138 :=
  ⟨algebraMap S_138 L_138 (za_138 i), algebraMap_mem_Bsub_138 _⟩

/-- `M = (z₁,z₂,z₃)B` (Nishimura, Lemma 1.3). -/
noncomputable def M_138 : Ideal Bsub_138 := Ideal.span (Set.range zB_138)

/-! ### Nishimura's (1.1.1), by a substitution rather than the regular-sequence induction

Lemma 1.1 of Nishimura shows that `P_k = (z_{1k},…,z_{mk})S_k` is a prime ideal generated by an
`S_k`-regular sequence and that `p_h ∉ P_k` for `h ≤ k+1`.  For the application (Lemma 1.3, and
hence for `M ≠ B`) all one needs is *some* prime of `S` containing `z_{1(k+1)}, z_{2(k+1)}` and
avoiding `q_{k+1}`, and that can be produced directly, without any regular-sequence theory:
substitute

  `a_{1(k+1)} ↦ -z_{1k}/q_k^{ε_k}`,  `a_{2(k+1)} ↦ -z_{2k}/q_k^{ε_k}`

into `S` (all other variables fixed) and take the kernel `𝔮_k` of the resulting map to `Q(R)`.
It is prime because `Q(R)` is a field; it kills `z_{i(k+1)} = z_{ik} + a_{i(k+1)}q_k^{ε_k}` by
construction; and it does **not** contain `q_{k+1} = p₁⋯p_{k+1}`, because Heitmann's numbering
condition `p_h ∈ S_{h-2}` says that *none* of `p₁,…,p_{k+1}` involves the two substituted
variables, so the substitution fixes `q_{k+1}` — which is nonzero.

This is exactly the role (1.1.1) plays; what it does *not* give is `𝔮_k ⊆ N`, which is where
Nishimura's primality statement is genuinely used. -/

/-- The substitution `a_{i(k+1)} ↦ -z_{ik}/q_k^{ε_k}` for `i = 1, 2`, identity elsewhere. -/
noncomputable def psiVar_138 (k : ℕ) : Var_138 → L_138
  | Sum.inl (i, j) =>
      if j = k ∧ i ≠ 2 then
        -(algebraMap S_138 L_138 (zz_138 i k)) / (algebraMap S_138 L_138 (q_138 k)) ^ (k + 1)
      else algebraMap S_138 L_138 (X (Sum.inl (i, j)))
  | Sum.inr i => algebraMap S_138 L_138 (X (Sum.inr i))

/-- The substitution homomorphism `S → Q(R)`. -/
noncomputable def Psi_138 (k : ℕ) : S_138 →+* L_138 :=
  eval₂Hom ((algebraMap S_138 L_138).comp (C : ℚ →+* S_138)) (psiVar_138 k)

@[simp] theorem Psi_138_X (k : ℕ) (v : Var_138) : Psi_138 k (X v) = psiVar_138 k v := by
  simp [Psi_138]

theorem eval₂Hom_self_138 (f : S_138 →+* L_138) :
    eval₂Hom (f.comp (C : ℚ →+* S_138)) (fun v => f (X v)) = f :=
  MvPolynomial.ringHom_ext (fun r => by rw [eval₂Hom_C]; rfl) (fun v => by rw [eval₂Hom_X'])

/-- The substitution fixes every polynomial that does not involve the two substituted variables,
i.e. everything in `S_k`. -/
theorem Psi_138_of_mem_Sk {k : ℕ} {g : S_138} (hg : g ∈ Sk_138 k) :
    Psi_138 k g = algebraMap S_138 L_138 g := by
  have hvars : (↑g.vars : Set Var_138) ⊆ Vars_138 k := (mem_supported ..).1 hg
  have hself := congrArg (fun F : S_138 →+* L_138 => F g)
    (eval₂Hom_self_138 (algebraMap S_138 L_138))
  rw [← hself, Psi_138]
  change eval₂ ((algebraMap S_138 L_138).comp (C : ℚ →+* S_138)) (psiVar_138 k) g =
      eval₂ ((algebraMap S_138 L_138).comp (C : ℚ →+* S_138))
        (fun v => algebraMap S_138 L_138 (X v)) g
  refine eval₂_congr (f := (algebraMap S_138 L_138).comp (C : ℚ →+* S_138)) (p := g)
      (g₁ := psiVar_138 k) (g₂ := fun v => algebraMap S_138 L_138 (X v)) ?_
  intro v c hc hcoeff
  have hv : v ∈ g.vars := mem_vars_iff_mem_support .. |>.2 ⟨c, by simpa using hcoeff, hc⟩
  have hv' : v ∈ Vars_138 k := hvars hv
  match v with
  | Sum.inr i => rfl
  | Sum.inl (i, j) =>
      have : j < k := hv' (i, j) rfl
      simp only [psiVar_138]
      have hne : ¬ (j = k ∧ i ≠ 2) := fun hcon => absurd hcon.1 (by omega)
      simp only [hne, ite_false]

theorem aa_138_mem_Sk {i : Fin 3} {j k : ℕ} (h : j < k) : aa_138 i j ∈ Sk_138 k := by
  refine (mem_supported ..).2 ?_
  intro v hv
  simp only [aa_138, vars_X, Finset.coe_singleton, Set.mem_singleton_iff] at hv
  subst hv
  intro ij hij
  cases hij
  exact h

theorem p_138_mem_Sk' (j k : ℕ) (h : j ≤ k) : p_138 j ∈ Sk_138 k :=
  Sk_138_mono (by omega) (p_138_mem_Sk j)

theorem q_138_mem_Sk (j k : ℕ) (h : j ≤ k) : q_138 j ∈ Sk_138 k :=
  Subalgebra.prod_mem _ fun l hl =>
    p_138_mem_Sk' l k (by have := Finset.mem_range.1 hl; omega)

theorem zz_138_mem_Sk (i : Fin 3) (k : ℕ) : zz_138 i k ∈ Sk_138 k :=
  Subalgebra.add_mem _ (za_138_mem_Sk i k)
    (Subalgebra.sum_mem _ fun j hj =>
      Subalgebra.mul_mem _ (aa_138_mem_Sk (Finset.mem_range.1 hj))
        (Subalgebra.pow_mem _ (q_138_mem_Sk j k (le_of_lt (Finset.mem_range.1 hj))) _))

theorem zz_138_succ (i : Fin 3) (k : ℕ) :
    zz_138 i (k + 1) = zz_138 i k + aa_138 i k * (q_138 k) ^ (k + 1) := by
  simp [zz_138, Finset.sum_range_succ, add_assoc]

theorem algebraMap_q_138_ne_zero (k : ℕ) : algebraMap S_138 L_138 (q_138 k) ≠ 0 := fun h =>
  q_138_ne_zero k (IsFractionRing.injective S_138 L_138 (by simpa using h))

theorem Psi_138_q (k : ℕ) : Psi_138 k (q_138 k) = algebraMap S_138 L_138 (q_138 k) :=
  Psi_138_of_mem_Sk (q_138_mem_Sk k k le_rfl)

theorem Psi_138_zz_succ (k : ℕ) {i : Fin 3} (hi : i ≠ 2) : Psi_138 k (zz_138 i (k + 1)) = 0 := by
  rw [zz_138_succ, map_add, map_mul, map_pow, Psi_138_of_mem_Sk (zz_138_mem_Sk i k),
    Psi_138_of_mem_Sk (q_138_mem_Sk k k le_rfl)]
  have hX : aa_138 i k = X (Sum.inl (i, k)) := rfl
  have hif : psiVar_138 k (Sum.inl (i, k)) =
      -(algebraMap S_138 L_138 (zz_138 i k)) / (algebraMap S_138 L_138 (q_138 k)) ^ (k + 1) := by
    simp [psiVar_138, hi]
  rw [hX, Psi_138_X, hif,
    div_mul_cancel₀ _ (pow_ne_zero (k + 1) (algebraMap_q_138_ne_zero k))]
  ring

/-- `𝔮_k`, a prime ideal of `S` containing `z_{1(k+1)}` and `z_{2(k+1)}` but not `q_{k+1}`. -/
noncomputable def Q_138 (k : ℕ) : Ideal S_138 := RingHom.ker (Psi_138 k)

instance Q_138_isPrime (k : ℕ) : (Q_138 k).IsPrime := RingHom.ker_isPrime (Psi_138 k)

theorem zz_138_mem_Q (k : ℕ) {i : Fin 3} (hi : i ≠ 2) : zz_138 i (k + 1) ∈ Q_138 k :=
  Psi_138_zz_succ k hi

/-- The numerator of `α_k` lies in `𝔮_k`. -/
theorem F_138_mem_Q (k : ℕ) : F_138 (zz_138 0 (k + 1)) (zz_138 1 (k + 1)) ∈ Q_138 k :=
  Ideal.mul_mem_right _ _ (zz_138_mem_Q k (by decide))

/-- **Nishimura (1.1.1)**: `q_{k+1} = p₁⋯p_{k+1} ∉ 𝔮_k`.  This is where Heitmann's numbering
condition `p_h ∈ S_{h-2}` is used. -/
theorem q_138_notMem_Q (k : ℕ) : q_138 k ∉ Q_138 k := by
  intro h
  simp only [Q_138, RingHom.mem_ker, Psi_138_q] at h
  exact algebraMap_q_138_ne_zero k h

end DartLean
