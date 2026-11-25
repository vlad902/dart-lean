module

public import DartLean.Slop.RingTheorems.T_100564
public import DartLean.Slop.RingTheorems.T_100565
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.Distributive.DistributiveRightGoldie
public import DartLean.Slop.Distributive.DistributiveRightGoldieOre
public import DartLean.Slop.Distributive.DistributiveMinimalPrimeAnn
public import DartLean.Slop.Distributive.DistributiveLayerDim

@[expose] public section

universe u

namespace DartLean

/-! # `T_101327` — right distributive ∧ left Goldie ⟹ right Goldie ∧ right Ore

**Strengthened** from the pending row's conclusion "right Goldie" by adding "right Ore".

**Proof.**  Let `R` be right distributive (`P_104.right`) and left Goldie (`P_86.left`, i.e. finite
left uniform dimension and ACC on left annihilators).

1. *Finite right uniform dimension* is `T_100565` (right distributive ∧ finite left uniform
   dimension).
2. *ACC on right annihilators* (`P_89_right_of_P_104_right_of_P_86_left`, the only new step;
   assembled from `DistributiveRightGoldie.P_89_right_of_family`, with inputs F1, F3, F4 below).
   Equivalently DCC on left annihilators.  Sketch: the nilpotent elements form a nil subring
   (Tuganbaev, *Semidistributive Modules and Rings* (1998), 8.35(4)), nilpotent by Lanski's
   theorem for left Goldie rings, so it is the prime radical `P` and `R/P` is reduced
   (8.35(7)).  `R` has finitely many minimal primes (left Goldie); they are completely prime and pairwise comaximal (right distributivity), and lifting the CRT idempotents across
   `P` (idempotents are central in a distributive ring) splits `R` into finitely many factors with
   domain top `R/P`.  In such a factor, every `c ∉ P` satisfies `c Pⁱ = Pⁱ` (Hopfian argument
   using finite left uniform dimension), the layers `Pⁱ/Pⁱ⁺¹` are left vector spaces over the left
   quotient division ring `K` of `R/P`, and the pairing `Pⁱ/Pⁱ⁺¹ × P^{h-1-i} → P^{h-1}` has zero
   left kernel (Stephenson) and finite-codimension kernels on finite test sets (Hom bound along a
   composition series of `P^{h-1}`, `DistributiveLayerDim`), which bounds every
   `dim_K Pⁱ/Pⁱ⁺¹` by `dim_K P^{h-1} < ∞`.  A proper left annihilator `H` lies in `P` and
   `H ∩ Pⁱ` maps onto a `K`-subspace of each layer, so a strictly descending chain of left
   annihilators strictly decreases a finite total dimension.
3. *Right Goldie* is `T_116` (`P_86.right ↔ P_89.right ∧ P_85.right`).
4. *Right Ore* is `T_100564` (right distributive ∧ ACC on right annihilators ∧ finite left uniform
   dimension).

Tuganbaev's monograph (8.35, 9.20, 9.31) proves neighbouring results with Goldie
or annihilator hypotheses on both sides, not this one-sided statement; no published source is known.
-/

variable {R : Type u} [Ring R]

open LayerAnnihilatorDCC
open DistributiveUniformDim (IsCP)
open DistributiveRightGoldie (Good pw P_89_right_of_family)

/-- **Input F1e** (nonzero right annihilators of minimal primes).  Every minimal prime `P`
of a right distributive left Goldie ring has `r(P) ≠ 0`: products of `K` elements of `P` are
killed by some `t ∉ P` (Shin's lemma for the NI ring `R` plus right Ore for `P` against
`R ∖ P`), the whole torsion is killed by one `t₀ ∉ P` (ACC on left annihilators), and
`w = a₁ ⋯ aⱼ t₀ ≠ 0` with `j` maximal works (`DistributiveMinimalPrimeAnn.exists_rann_ne_zero`). -/
theorem exists_rann_ne_zero_of_P_104_right_of_P_86_left (hd : P_104.right R)
    (hg : P_86.left R) (P : TwoSidedIdeal R) (hP : Minimal IsPrimeIdeal P) :
    ∃ w : R, w ≠ 0 ∧ ∀ a ∈ P, a * w = 0 :=
  DistributiveMinimalPrimeAnn.exists_rann_ne_zero hd hg hP

/-- **Input F1d** (finitely many minimal primes).  A right distributive left Goldie ring has only
finitely many minimal prime ideals: distinct minimal primes are completely prime, hence
comaximal, so their right annihilators (nonzero by F1e) are independent left ideals. -/
theorem finite_minimalPrimes_of_P_104_right_of_P_86_left (hd : P_104.right R)
    (hg : P_86.left R) : {P : TwoSidedIdeal R | Minimal IsPrimeIdeal P}.Finite :=
  DistributiveNilpotents.finite_minimalPrimes_of_rann hd hg.1
    (DistributiveNilpotents.P_34_of_P_104_right_of_P_86_left hd hg)
    (exists_rann_ne_zero_of_P_104_right_of_P_86_left hd hg)

/-- **Input F1** (finite splitting data).  A right distributive left Goldie ring has a finite
family of pairwise incomparable completely prime ideals with nilpotent intersection: its minimal
primes.  They are completely prime and the nilpotent elements form a nilpotent set
(`DistributiveNilpotents`, Tuganbaev 8.35 with Lanski); finiteness is F1d. -/
theorem exists_cp_family_of_P_104_right_of_P_86_left (hd : P_104.right R) (hg : P_86.left R) :
    ∃ F : Finset (Set R), (∀ Q ∈ F, IsCP Q) ∧ (∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q) ∧
      ∃ K : ℕ, ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ DistributiveRightGoldie.NN F) →
        l.prod = 0 := by
  classical
  have h34 := DistributiveNilpotents.P_34_of_P_104_right_of_P_86_left hd hg
  obtain ⟨K, hK⟩ := DistributiveNilpotents.exists_nil_prod_eq_zero hd hg
  have hfin := finite_minimalPrimes_of_P_104_right_of_P_86_left hd hg
  refine ⟨hfin.toFinset.image (fun P : TwoSidedIdeal R => (P : Set R)), ?_, ?_, K, ?_⟩
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    have hcp : P.asIdeal.IsPrime := h34 P (hfin.mem_toFinset.mp hP)
    exact
      { zero_mem := P.zero_mem
        add_mem := fun hx hy => P.add_mem hx hy
        mul_left := fun r _ hx => P.mul_mem_left r _ hx
        mul_right := fun r hx => P.mul_mem_right _ r hx
        one_not_mem := fun h1 => hcp.ne_top (Ideal.eq_top_of_isUnit_mem _
          (show (1 : R) ∈ P.asIdeal from TwoSidedIdeal.mem_asIdeal.mpr h1) isUnit_one)
        mem_or_mem := fun h => hcp.mem_or_mem h }
  · intro Q hQ Q' hQ' hle
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hQ'
    have hPmin := hfin.mem_toFinset.mp hP
    have hP'min := hfin.mem_toFinset.mp hP'
    have hle' : P' ≤ P := fun x hx => hle hx
    exact congrArg _ (le_antisymm hle' (hPmin.2 hP'min.1 hle'))
  · intro l hl hlN
    refine hK l hl fun x hx => isNilpotent_of_mem_primeRadical (mem_primeRadical.mpr ?_)
    intro P hP
    obtain ⟨Q, hQ, hQP⟩ := exists_isMinimalPrimeIdeal_le hP
    exact hQP (hlN x hx _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hQ)))

/-- **Input F3** (left Ore modulo each member).  For a family as in
`exists_cp_family_of_P_104_right_of_P_86_left`, each domain `R / Q` satisfies the left Ore
condition: it embeds as a left ideal `R w` (`l(w) = Q`, via a lifted central CRT idempotent), so it
has finite left uniform dimension (`DistributiveRightGoldieOre.left_ore`). -/
theorem left_ore_of_P_104_right_of_P_86_left (hd : P_104.right R) (hg : P_86.left R)
    {F : Finset (Set R)} (hF : ∀ Q ∈ F, IsCP Q) (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q)
    {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ DistributiveRightGoldie.NN F) → l.prod = 0) :
    ∀ Q ∈ F, ∀ x, x ∉ Q → ∀ u : R, ∃ c, c ∉ Q ∧ ∃ d, c * u - d * x ∈ Q :=
  fun _ hQ _ hx u => DistributiveRightGoldieOre.left_ore hF hinc hK hd hg.1
    (P_89_left_of_wellFoundedGT hg.2) hQ hx u

/-- **Input F4** (finite layers).  For a family as above, the `S`-divisible left ideals of each
layer `Nⁱ / Nⁱ⁺¹` (`N = ⋂ F`, `S = R ∖ ⋃ F`) satisfy DCC: on the component of each `Q ∈ F` they
embed into the subspaces of a finite-dimensional space over the left quotient division ring of
`R / Q` (`DistributiveLayerDim.wellFoundedLT_layer`). -/
theorem wellFoundedLT_layer_of_P_104_right_of_P_86_left (hd : P_104.right R) (hg : P_86.left R)
    {F : Finset (Set R)} (hF : ∀ Q ∈ F, IsCP Q) (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q)
    {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ DistributiveRightGoldie.NN F) → l.prod = 0) :
    ∀ i, 1 ≤ i → i < K → WellFoundedLT {V : Ideal R // IsDivLayer (Good F) (pw F) i V} :=
  fun _ hi _ => DistributiveLayerDim.wellFoundedLT_layer hF hinc hK hd hg.1
    (P_89_left_of_wellFoundedGT hg.2) hi

/-- Right distributive ∧ left Goldie ⟹ ACC on right annihilators:
`DistributiveRightGoldie.P_89_right_of_family` applied to the family of `exists_cp_family_of_P_104_right_of_P_86_left`, with inputs F3 and F4. -/
theorem P_89_right_of_P_104_right_of_P_86_left (hd : P_104.right R) (hg : P_86.left R) :
    P_89.right R := by
  obtain ⟨F, hF, hinc, K, hK⟩ := exists_cp_family_of_P_104_right_of_P_86_left hd hg
  exact P_89_right_of_family hd (P_89_left_of_wellFoundedGT hg.2) hF hinc hK
    (left_ore_of_P_104_right_of_P_86_left hd hg hF hinc hK)
    (wellFoundedLT_layer_of_P_104_right_of_P_86_left hd hg hF hinc hK)

/-- **T_101327** (matching `T_101327/LOG.yaml`, side codes `3:104 ∧ 2:86 ⟹ 3:86 ∧ 3:94`):
*right distributive ∧ left Goldie ⟹ right Goldie ∧ right Ore.* -/
@[dart_ring_theorem]
theorem T_101327 : P_104.right R ∧ P_86.left R → P_86.right R ∧ P_94.right R := by
  rintro ⟨hd, hg⟩
  have h85l : P_85.left R := (T_116_mirror.mp hg).2
  have h89r := P_89_right_of_P_104_right_of_P_86_left hd hg
  exact ⟨T_116.mpr ⟨h89r, T_100565 ⟨hd, h85l⟩⟩, T_100564 ⟨hd, h89r, h85l⟩⟩

end DartLean
