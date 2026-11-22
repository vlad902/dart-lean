module

public import DartLean.Slop.Dimension.Catenary
public import DartLean.Slop.Products.PiSpectrum

@[expose] public section

universe u

namespace DartLean

/-!
# Catenarity and disjoint unions: `Spec` of a finite product

The order-theoretic half of the treatment of `P_131` (catenary) and `P_132` (universally
catenary).

`IsCatenaryOrder` (`DartLean/Slop/RingProperties/P_131/Def.lean`) is a *pair-local* condition:
between any two comparable elements there is a saturated chain, and all saturated chains between
the same pair have the same length.  Both clauses only ever look at the interval `[p, q]`, so the
notion is blind to a decomposition of the order into mutually incomparable pieces — this is
`IsCatenaryOrder.of_cover` below, the converse of `Catenary.lean`'s `IsCatenaryOrder.subtype`.

Applied to `Spec (∏ᵢRᵢ)` for a **finite** family, the pieces are
`specPiece R j = {P | Pi.single j 1 ∉ P}`, each order-isomorphic to `Spec (R j)`
(`PiSpec.specPieceOrderIso`).  Two primes in different pieces are never comparable, and finiteness
puts every prime in some piece — this is exactly the `Finite ι` step of
`DartLean/Slop/Products/PiSpectrum.lean`, and it is what an infinite product denies.
-/

section Order

variable {α : Type*} [PartialOrder α] {ι : Type*}

/-- **Catenarity is preserved by disjoint unions of orders.**  If `α` is covered by a family of
subsets such that comparable elements always lie in a common member, and each member is catenary
as a subtype, then `α` is catenary.

The separation hypothesis `hsep` does double duty: it makes each `s i` order-convex (so covering
inside a piece is covering in `α`, `covBy_coe_iff`) and it confines every saturated chain to the
piece containing its head. -/
theorem IsCatenaryOrder.of_cover (s : ι → Set α)
    (hcover : ∀ a : α, ∃ i, a ∈ s i)
    (hsep : ∀ (i j : ι) (x y : α), x ∈ s i → y ∈ s j → x ≤ y → s i = s j)
    (h : ∀ i, IsCatenaryOrder (s i)) : IsCatenaryOrder α := by
  have hmem : ∀ (i : ι) (x y : α), x ∈ s i → x ≤ y → y ∈ s i := by
    intro i x y hx hxy
    obtain ⟨k, hk⟩ := hcover y
    rw [hsep i k x y hx hk hxy]
    exact hk
  have hconn : ∀ i, (s i).OrdConnected := fun i =>
    ⟨fun x hx _ _ _ hz => hmem i x _ hx hz.1⟩
  have hstrict : ∀ i, StrictMono (Subtype.val : s i → α) := fun _ _ _ hab => hab
  constructor
  · intro p q hpq
    obtain ⟨i, hp⟩ := hcover p
    have hq : q ∈ s i := hmem i p q hp hpq
    obtain ⟨u, hu1, hu2, hu3⟩ := (h i).1 ⟨p, hp⟩ ⟨q, hq⟩ hpq
    refine ⟨u.map Subtype.val (hstrict i), ?_, ?_,
      fun k => (covBy_coe_iff (hconn i)).mpr (hu3 k)⟩
    · rw [LTSeries.head_map, hu1]
    · rw [LTSeries.last_map, hu2]
  · intro p q t v ht hv
    obtain ⟨i, hp⟩ := hcover p
    have hin : ∀ (w : LTSeries α), IsSaturatedChain p q w → ∀ k, w k ∈ s i := by
      intro w hw k
      have hle := w.head_le k
      rw [hw.1] at hle
      exact hmem i p (w k) hp hle
    have hq : q ∈ s i := by
      have := hin t ht (Fin.last t.length)
      rwa [show t (Fin.last t.length) = q from ht.2.1] at this
    have sat : ∀ (w : LTSeries α) (hw : IsSaturatedChain p q w),
        IsSaturatedChain (⟨p, hp⟩ : s i) ⟨q, hq⟩
          ⟨w.length, fun k => ⟨w k, hin w hw k⟩, fun k => w.step k⟩ :=
      fun w hw => ⟨Subtype.ext hw.1, Subtype.ext hw.2.1,
        fun k => (covBy_coe_iff (hconn i)).mp (hw.2.2 k)⟩
    exact (h i).2 ⟨p, hp⟩ ⟨q, hq⟩ _ _ (sat t ht) (sat v hv)

end Order

namespace PiSpec

variable {ι : Type u} (R : ι → Type u) [∀ i, CommRing (R i)]

/-- The `j`-th component of `Spec (∏ᵢRᵢ)`: the primes that miss the `j`-th coordinate
idempotent — equivalently, those containing `ker (Pi.evalRingHom R j)`. -/
def specPiece (j : ι) : Set (PrimeSpectrum (∀ i, R i)) := {P | idem R j ∉ P.asIdeal}

variable {R}

theorem mem_specPiece {j : ι} {P : PrimeSpectrum (∀ i, R i)} :
    P ∈ specPiece R j ↔ idem R j ∉ P.asIdeal := Iff.rfl

variable (R)

/-- **Each component of `Spec (∏ᵢRᵢ)` is `Spec` of the corresponding factor.**  The maps are
`Ideal.comap` and `Ideal.map` along the surjection `Pi.evalRingHom R j`; they are mutually inverse
on this component because such a prime contains `ker (Pi.evalRingHom R j)`
(`PiSpec.comap_map_eval`).  No finiteness. -/
def specPieceOrderIso (j : ι) : PrimeSpectrum (R j) ≃o specPiece R j where
  toFun p :=
    ⟨⟨Ideal.comap (Pi.evalRingHom R j) p.asIdeal, Ideal.comap_isPrime _ _⟩, by
      have : (1 : R j) ∉ p.asIdeal := fun h => p.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2 h)
      simpa [specPiece, Ideal.mem_comap, eval_idem_self] using this⟩
  invFun P :=
    have := P.val.isPrime
    ⟨Ideal.map (Pi.evalRingHom R j) P.val.asIdeal, map_isPrime P.property⟩
  left_inv p := by
    apply PrimeSpectrum.ext
    exact Ideal.map_comap_of_surjective _ (evalRingHom_surjective j) p.asIdeal
  right_inv P := by
    have := P.val.isPrime
    apply Subtype.ext
    apply PrimeSpectrum.ext
    exact comap_map_eval P.property
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, ← Subtype.coe_le_coe, ← PrimeSpectrum.asIdeal_le_asIdeal]
    exact Ideal.comap_le_comap_iff_of_surjective _ (evalRingHom_surjective j) _ _

/-- **`Spec` of a finite product is the disjoint union of the `Spec`s of the factors, as far as
catenarity is concerned.**  Every prime of `∏ᵢRᵢ` lies in exactly one component
(`PiSpec.exists_idem_notMem`, the `Finite ι` step), primes in different components are never
comparable (a containment would force `1` into the larger prime), and each component is
order-isomorphic to `Spec` of a factor. -/
theorem isCatenaryOrder_pi [Finite ι] (h : ∀ i, IsCatenaryOrder (PrimeSpectrum (R i))) :
    IsCatenaryOrder (PrimeSpectrum (∀ i, R i)) := by
  refine IsCatenaryOrder.of_cover (specPiece R) (fun P => ?_) (fun j k P Q hP hQ hPQ => ?_)
    (fun j => IsCatenaryOrder.of_orderIso (specPieceOrderIso R j) (h j))
  · have := P.isPrime
    obtain ⟨j, hj⟩ := exists_idem_notMem R P.asIdeal
    exact ⟨j, hj⟩
  · -- comparable primes lie in the same component
    have := P.isPrime
    have := Q.isPrime
    have hjk : j = k := by
      by_contra hne
      have hPQ' : P.asIdeal ≤ Q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal P Q).2 hPQ
      have h1 : 1 - idem R j ∈ Q.asIdeal := hPQ' (one_sub_idem_mem hP)
      have h2 : 1 - idem R k ∈ Q.asIdeal := one_sub_idem_mem hQ
      have h3 : idem R j ∈ Q.asIdeal := by
        have := Q.asIdeal.mul_mem_left (idem R j) h2
        rwa [mul_sub, mul_one, idem_mul_idem_of_ne hne, sub_zero] at this
      have hone : (1 : ∀ i, R i) ∈ Q.asIdeal := by
        have := Q.asIdeal.add_mem h1 h3
        simpa using this
      exact Q.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2 hone)
    subst hjk
    rfl

end PiSpec

/-! ## Binary products

`PiSpec.isCatenaryOrder_pi` specialised to `A × B` through `RingEquiv.piFinTwo ![A, B]`, for rings
DART presents as a product of two factors (e.g. `RING_000150`, the `10`-adic numbers
`≅ ℤ₂ × ℤ₅`).  Stated for `Type 0` factors: `PiSpec.isCatenaryOrder_pi` forces the index type and
the factors into a common universe, and the index here is `Fin 2 : Type 0`. -/

section Prod

variable (A B : Type) [CommRing A] [CommRing B]

/-- The two-element family `![A, B]`. -/
abbrev pairFam : Fin 2 → Type := ![A, B]

local instance instCommRingPairFam : ∀ i, CommRing (pairFam A B i)
  | 0 => inferInstanceAs (CommRing A)
  | 1 => inferInstanceAs (CommRing B)

/-- **A product of two catenary commutative rings is catenary.** -/
theorem isCatenaryOrder_prod (hA : IsCatenaryOrder (PrimeSpectrum A))
    (hB : IsCatenaryOrder (PrimeSpectrum B)) : IsCatenaryOrder (PrimeSpectrum (A × B)) := by
  have hpi : IsCatenaryOrder (PrimeSpectrum (∀ i, pairFam A B i)) := by
    refine PiSpec.isCatenaryOrder_pi (pairFam A B) ?_
    intro i
    match i with
    | 0 => exact hA
    | 1 => exact hB
  exact IsCatenaryOrder.of_orderIso
    (PrimeSpectrum.comapEquiv (RingEquiv.piFinTwo (pairFam A B))) hpi

end Prod

/-! ## The same decomposition from a complete family of orthogonal idempotents

`P_132` (universally catenary) needs the disjoint-union argument for an arbitrary finitely
generated algebra `B` over `∏ᵢRᵢ`, which is *not* itself a literal product.  What survives is the
idempotent structure: the images `fᵢ` of the coordinate idempotents are a complete orthogonal
family in `B`, and that alone splits `Spec B`. -/

/-- `Spec` of a surjective image of `B` is the set of primes of `B` containing the kernel,
as an order isomorphism (`Ideal.comap` / `Ideal.map`). -/
def specOrderIsoOfSurjective {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)
    (hφ : Function.Surjective φ) :
    PrimeSpectrum C ≃o ↥{Q : PrimeSpectrum B | RingHom.ker φ ≤ Q.asIdeal} where
  toFun q :=
    ⟨⟨Ideal.comap φ q.asIdeal, Ideal.comap_isPrime _ _⟩, fun x hx => by
      change φ x ∈ q.asIdeal
      rw [show φ x = 0 from hx]
      exact q.asIdeal.zero_mem⟩
  invFun Q :=
    have := Q.val.isPrime
    ⟨Ideal.map φ Q.val.asIdeal, Ideal.map_isPrime_of_surjective hφ Q.property⟩
  left_inv q := PrimeSpectrum.ext (Ideal.map_comap_of_surjective _ hφ _)
  right_inv Q := by
    have := Q.val.isPrime
    have hcm : Ideal.comap φ (Ideal.map φ Q.val.asIdeal) = Q.val.asIdeal := by
      rw [Ideal.comap_map_of_surjective _ hφ, sup_eq_left]
      exact Q.property
    exact Subtype.ext (PrimeSpectrum.ext hcm)
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, ← Subtype.coe_le_coe, ← PrimeSpectrum.asIdeal_le_asIdeal]
    exact Ideal.comap_le_comap_iff_of_surjective _ hφ _ _

/-- **`Spec` of a ring with a complete orthogonal family of idempotents splits.**  If `B` carries
finitely many orthogonal idempotents summing to `1` and every `B ⧸ (1 - fᵢ)` is catenary, then `B`
is catenary.  Specialised at `fᵢ = ` the images of the coordinate idempotents of `∏ᵢRᵢ`, this is
what makes `MP_5` work for `P_132`. -/
theorem isCatenaryOrder_of_orthogonalIdempotents {B : Type u} [CommRing B] {κ : Type*}
    [Fintype κ] (f : κ → B) (hidem : ∀ i, IsIdempotentElem (f i))
    (hortho : ∀ i j, i ≠ j → f i * f j = 0) (hsum : ∑ i, f i = 1)
    (h : ∀ i, IsCatenaryOrder (PrimeSpectrum (B ⧸ Ideal.span {1 - f i}))) :
    IsCatenaryOrder (PrimeSpectrum B) := by
  classical
  set s : κ → Set (PrimeSpectrum B) := fun i =>
    {Q : PrimeSpectrum B | RingHom.ker (Ideal.Quotient.mk (Ideal.span {1 - f i})) ≤ Q.asIdeal}
    with hs
  have hmem : ∀ (i : κ) (Q : PrimeSpectrum B), Q ∈ s i ↔ 1 - f i ∈ Q.asIdeal := by
    intro i Q
    simp only [hs, Set.mem_ofPred_eq, Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe]
  have hnot : ∀ (i : κ) (Q : PrimeSpectrum B), Q ∈ s i ↔ f i ∉ Q.asIdeal := by
    intro i Q
    have := Q.isPrime
    rw [hmem]
    constructor
    · intro hle hf
      exact Q.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2 (by
        simpa using Q.asIdeal.add_mem hle hf))
    · intro hf
      have h0 : f i * (1 - f i) ∈ Q.asIdeal := by
        rw [mul_sub, mul_one, (hidem i).eq, sub_self]
        exact Q.asIdeal.zero_mem
      exact (Q.isPrime.mem_or_mem h0).resolve_left hf
  refine IsCatenaryOrder.of_cover s (fun Q => ?_) (fun i j P Q hP hQ hPQ => ?_) (fun i => ?_)
  · have := Q.isPrime
    by_contra hcon
    have hall : ∀ i, f i ∈ Q.asIdeal := fun i => by
      by_contra hf
      exact hcon ⟨i, (hnot i Q).2 hf⟩
    exact Q.isPrime.ne_top
      (Ideal.eq_top_iff_one _ |>.2 (hsum ▸ Ideal.sum_mem _ fun i _ => hall i))
  · have := P.isPrime
    have := Q.isPrime
    have hij : i = j := by
      by_contra hne
      have hPQ' : P.asIdeal ≤ Q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal P Q).2 hPQ
      have h1 : 1 - f i ∈ Q.asIdeal := hPQ' ((hmem i P).1 hP)
      have h2 : 1 - f j ∈ Q.asIdeal := (hmem j Q).1 hQ
      have h3 : f i ∈ Q.asIdeal := by
        have := Q.asIdeal.mul_mem_left (f i) h2
        rwa [mul_sub, mul_one, hortho i j hne, sub_zero] at this
      exact Q.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2 (by
        simpa using Q.asIdeal.add_mem h1 h3))
    subst hij
    rfl
  · exact IsCatenaryOrder.of_orderIso
      (specOrderIsoOfSurjective (Ideal.Quotient.mk (Ideal.span {1 - f i}))
        Ideal.Quotient.mk_surjective) (h i)

end DartLean
