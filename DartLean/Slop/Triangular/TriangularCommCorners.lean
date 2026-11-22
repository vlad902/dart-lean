module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.RingProperties.P_29.Meta
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_51.Meta
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

universe u

namespace DartLean

/-! # Triangular rings with commutative corners

`RING_000019 = [[ℤ, ℚ], [0, ℚ]]`, `RING_000020 = [[ℚ, k], [0, k]]` and `RING_000029 =
[[ℤ/(4), (2)], [0, ℤ/(4)]]` are all of the shape `Triangular A B N` with **`A` and `B`
commutative**, and DART records the same four "residual" facts for each of them, always with the
same reason.  All four are proved here once, for an arbitrary such ring:

* `Triangular.commutator_mem_jacobson` — the structural input: `[[A, N], [0, B]]` is commutative
  modulo the square-zero ideal of off-diagonal entries, which sits inside `J`.
* `Triangular.P_51` — *"satisfies `(xy - yx)²`"* (DART's own reason for all three rings).
* `Triangular.P_96` — *"`R/J(R)` is a commutative ring"* (DART's own reason for all three).
* `Triangular.P_34` — 2-primal; in fact **every** prime two-sided ideal is completely prime.
* `Triangular.not_P_29` — *"the top is `A/J(A) × B/J(B)`"*, never simple.

Two of the ingredients are stated for an arbitrary ring, not just a triangular one:

* `P_96_of_commutator_mem_jacobson` — a ring that is commutative modulo `J(R)` is quasi-duo on the
  left (every maximal left ideal contains `J`, hence is two-sided);
* `P51.P_51_of_commutator_listProd` — if a product of `m` commutators always vanishes then `R` is
  a PI ring (the identity `[x₀,x₁][x₂,x₃]⋯`, monicity coming from
  `P51.coeff_listProd_eq_one` exactly as in `P_51_UT`).
-/

/-! ## Generic ring lemmas -/

/-- **A ring that is commutative modulo its Jacobson radical is left quasi-duo.**  Every maximal
left ideal `I` contains `J(R)`, so `x r = r x + (x r - r x) ∈ I` whenever `x ∈ I`. -/
theorem P_96_of_commutator_mem_jacobson {R : Type u} [Ring R]
    (h : ∀ x y : R, x * y - y * x ∈ Ring.jacobson R) : P_96.left R := by
  intro I hI x hx r
  have hJ : Ring.jacobson R ≤ I := Ring.jacobson_le_of_isMaximal I
  have h1 : x * r - r * x ∈ I := hJ (h x r)
  have h2 : r * x ∈ I := I.mul_mem_left r hx
  simpa using I.add_mem h1 h2

namespace P51

open P51UT

/-- **A ring in which every product of `m` commutators vanishes is a PI ring**, by the identity
`[x₀,x₁][x₂,x₃]⋯[x_{2m-2},x_{2m-1}]`.  This is the abstract content of `P_51_UT`. -/
theorem P_51_of_commutator_listProd (m : ℕ) {R : Type u} [Ring R]
    (h : ∀ l : List R, l.length = m → (∀ z ∈ l, ∃ a b : R, z = a * b - b * a) → l.prod = 0) :
    P_51 R := by
  classical
  refine ⟨2 * m, ((Finset.univ : Finset (Fin m)).toList.map (Qpoly m)).prod,
    ⟨((Finset.univ : Finset (Fin m)).toList.map (vword m)).prod, ?_, ?_⟩, ?_⟩
  · refine P51.coeff_listProd_eq_one (fun j => Set.range (emb m j)) (Qpoly m) (vword m)
      (fun j => P51.suppIn_mapDomain _ _) (fun j => P51.lettersIn_map _ _)
      (fun j => by
        rw [Qpoly, vword, P51.coeff_mapDomain_map _ (emb_injective m j), coeff_comm2]) _ ?_
    exact (Finset.nodup_toList _).imp fun {j j'} hj => emb_disjoint m hj
  · refine P51.length_le_of_mem_support_listProd (Qpoly m) (vword m) _ fun j _ => ?_
    rw [Qpoly, vword]
    exact P51.length_le_of_mem_support_mapDomain (emb m j) comm2 comm2_monic
  · intro r
    rw [map_list_prod]
    refine h _ (by simp) fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    rw [Qpoly, P51.evalPI_mapDomain, evalPI_comm2]
    exact ⟨_, _, rfl⟩

end P51

/-! ## Triangular rings with commutative corners -/

namespace Triangular

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- An element of a triangular ring whose diagonal part vanishes is off-diagonal. -/
theorem eq_off_of_fst_eq_zero {x : Triangular A B N} (h : x.fst = 0) : x = off x.snd.val := by
  conv_lhs => rw [← mk_fst_snd x]
  rw [h, off]
  rfl

variable (hA : ∀ a a' : A, a * a' = a' * a) (hB : ∀ b b' : B, b * b' = b' * b)

include hA hB in
/-- **A triangular ring with commutative corners is commutative modulo its off-diagonal ideal**:
the commutator of two elements has zero diagonal part. -/
theorem fst_commutator_eq_zero (x y : Triangular A B N) : (x * y - y * x).fst = 0 := by
  have h1 : (x * y - y * x).fst = x.fst * y.fst - y.fst * x.fst := by
    rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul]
  rw [h1, sub_eq_zero]
  exact Prod.ext (hA _ _) (hB _ _)

include hA hB in
/-- The commutator of two elements of a triangular ring with commutative corners is an
off-diagonal element. -/
theorem commutator_eq_off (x y : Triangular A B N) :
    x * y - y * x = off (x * y - y * x).snd.val :=
  eq_off_of_fst_eq_zero (fst_commutator_eq_zero hA hB x y)

include hA hB in
/-- **DART's reason for `PROP_000096`** (*"`R/J(R)` is a commutative ring"*): every commutator of a
triangular ring with commutative corners lies in the Jacobson radical. -/
theorem commutator_mem_jacobson (x y : Triangular A B N) :
    x * y - y * x ∈ Ring.jacobson (Triangular A B N) := by
  rw [commutator_eq_off hA hB x y]
  exact off_mem_jacobson _

include hA hB in
/-- **`PROP_000096` (quasi-duo) for a triangular ring with commutative corners.** -/
theorem P_96 : P_96.left (Triangular A B N) :=
  P_96_of_commutator_mem_jacobson (commutator_mem_jacobson hA hB)

include hA hB in
/-- **`PROP_000051` (polynomial identity) for a triangular ring with commutative corners**:
DART's own witness `(xy - yx)²`, i.e. a product of `m = 2` commutators. -/
theorem P_51 : P_51 (Triangular A B N) := by
  refine P51.P_51_of_commutator_listProd 2 fun l hl hcomm => ?_
  obtain ⟨z, w, rfl⟩ := List.length_eq_two.mp hl
  obtain ⟨a, b, hz⟩ := hcomm z (by simp)
  obtain ⟨c, d, hw⟩ := hcomm w (by simp)
  rw [List.prod_cons, List.prod_cons, List.prod_nil, mul_one, hz, hw,
    commutator_eq_off hA hB a b, commutator_eq_off hA hB c d, off_mul_off]

/-- **Every off-diagonal element lies in every prime two-sided ideal**: `off n * r * off n = 0`. -/
theorem off_mem_of_isPrimeIdeal {P : TwoSidedIdeal (Triangular A B N)} (hP : IsPrimeIdeal P)
    (n : N) : off n ∈ P := by
  have key : ∀ r : Triangular A B N, off n * r * off n ∈ P := by
    intro r
    rw [off_mul, off_mul_off]
    exact P.zero_mem
  rcases hP.2 _ _ key with h | h <;> exact h

include hA hB in
/-- **`PROP_000034` (2-primal) for a triangular ring with commutative corners.**  In fact *every*
prime two-sided ideal is completely prime — minimality is never used. -/
theorem isPrime_asIdeal_of_isPrimeIdeal {P : TwoSidedIdeal (Triangular A B N)}
    (hP : IsPrimeIdeal P) : P.asIdeal.IsPrime := by
  refine ⟨(asIdeal_ne_top_iff P).mpr hP.1, ?_⟩
  intro a b hab
  have hab' : a * b ∈ P := TwoSidedIdeal.mem_asIdeal.mp hab
  have hsand : ∀ r : Triangular A B N, a * r * b ∈ P := by
    intro r
    have hc : (a * r).fst = (r * a).fst := by
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul]
      exact Prod.ext (hA _ _) (hB _ _)
    have hsub : a * r * b - r * a * b = (a * r - r * a) * b := (sub_mul _ _ _).symm
    have hfst : (a * r * b - r * a * b).fst = 0 := by
      rw [hsub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, hc, sub_self, zero_mul]
    have h1 : a * r * b - r * a * b ∈ P := by
      rw [eq_off_of_fst_eq_zero hfst]
      exact off_mem_of_isPrimeIdeal hP _
    have h2 : r * a * b ∈ P := by
      rw [mul_assoc]
      exact P.mul_mem_left r _ hab'
    simpa using P.add_mem h1 h2
  rcases hP.2 a b hsand with h | h
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr h)
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr h)

include hA hB in
theorem P_34 : P_34 (Triangular A B N) :=
  fun _ hP => isPrime_asIdeal_of_isPrimeIdeal hA hB hP.1

/-! ### The top of a triangular ring is never simple -/

theorem fstRingHom_surjective :
    Function.Surjective (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N)) :=
  fun p => ⟨TrivSqZeroExt.inl p, rfl⟩

/-- **`PROP_000029` (top simple) fails for every triangular ring** with both corners nontrivial:
`[[A, N], [0, B]]` surjects onto `A × B`, whose coordinate idempotent `(1, 0)` is central and
survives modulo the radical. -/
theorem not_P_29 [Nontrivial A] [Nontrivial B] : ¬ P_29 (Triangular A B N) := by
  intro h
  have : RingHomSurjective (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N)) :=
    ⟨fstRingHom_surjective⟩
  have htop : IsSimpleRing ((A × B) ⧸ Ring.jacobson (A × B)) :=
    isSimpleRing_quotJacobson_of_surjective
      (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N)) h
  refine not_isSimpleRing_quotient_jacobson_of_central_idempotent
    (e := ((1 : A), (0 : B))) ?_ ?_ ?_ ?_ htop
  · change ((1 : A), (0 : B)) * (1, 0) = (1, 0)
    simp
  · intro x
    change ((1 : A), (0 : B)) * x = x * (1, 0)
    exact Prod.ext (by simp) (by simp)
  · intro hc
    exact one_ne_zero (congrArg Prod.fst hc)
  · intro hc
    exact zero_ne_one (congrArg Prod.snd hc)

end Triangular

end DartLean
