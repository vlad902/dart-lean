module

public import DartLean.Slop.Products.UltraproductPIDJapanese
public import DartLean.Slop.RingTheorems.T_100336.Main
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover

@[expose] public section

/-!
# Products of characteristic-zero PIDs are universally Japanese

For a family `A i` of characteristic-zero principal ideal domains:

* every ultraproduct `∏_U A i` is a Bézout domain (`isBezout_UP`; the gcd identities hold
  coordinatewise), hence Prüfer, and it is N-2 (`UltraN2.isJapanese`), so by Lyu's Theorem 4
  (`T100336.isJapanese_of_finiteType_of_prufer`) it is universally Japanese (`P_139_UP`);
* every prime of `∏ A i` contains the nil-germ of some ultrafilter (`exists_nilGerm_le`), so
  `∏ A i` is universally Japanese (`P_139_pi`).

Source of the strategy: S. Lyu, *The Japanese and universally Japanese properties for valuation
rings and Prüfer domains*, J. Algebra (2025), arXiv:2502.12357 (Theorem 4); the N-2 step is a
direct Łoś argument replacing Lyu's Lemma 18.
-/

namespace DartLean

namespace UltraN2

open UPi

universe u

/-- **Every prime of a product contains the nil-germ of an ultrafilter** (the ultrafilter of
sets whose complementary indicator idempotent lies in the prime). -/
theorem exists_nilGerm_le {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    (Q : Ideal (∀ i, R i)) [hQ : Q.IsPrime] : ∃ U : Ultrafilter ι, nilGerm (R := R) U ≤ Q := by
  classical
  have hind_compl : ∀ Z : Set ι, ind R Z * ind R Zᶜ = 0 := fun Z => by
    funext i; by_cases h : i ∈ Z <;> simp [ind, h]
  let f : Filter ι :=
    { sets := {Z | ind R Zᶜ ∈ Q}
      univ_sets := by
        have : ind R (Set.univ : Set ι)ᶜ = 0 := by funext i; simp [ind]
        simp only [Set.mem_ofPred_eq, this, Q.zero_mem]
      sets_of_superset := by
        intro Z W hZ hZW
        have : ind R Wᶜ = ind R Wᶜ * ind R Zᶜ := by
          funext i
          by_cases hW : i ∈ W
          · simp [ind, hW]
          · have hZ' : i ∉ Z := fun h => hW (hZW h)
            simp [ind, hW, hZ']
        change ind R Wᶜ ∈ Q
        rw [this]
        exact Q.mul_mem_left _ hZ
      inter_sets := by
        intro Z W hZ hW
        have : ind R (Z ∩ W)ᶜ = ind R Zᶜ + ind R Wᶜ - ind R Zᶜ * ind R Wᶜ := by
          funext i
          by_cases h1 : i ∈ Z <;> by_cases h2 : i ∈ W <;> simp [ind, h1, h2]
        change ind R (Z ∩ W)ᶜ ∈ Q
        rw [this]
        exact Q.sub_mem (Q.add_mem hZ hW) (Q.mul_mem_right _ hZ) }
  have hf : ∀ s, sᶜ ∉ f ↔ s ∈ f := by
    intro s
    change ind R sᶜᶜ ∉ Q ↔ ind R sᶜ ∈ Q
    rw [compl_compl]
    constructor
    · intro h
      exact (hQ.mem_or_mem (hind_compl s ▸ Q.zero_mem)).resolve_left h
    · intro h h'
      have := Q.add_mem h' h
      rw [ind_add_ind_compl] at this
      exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 this)
  refine ⟨Ultrafilter.ofComplNotMemIff f hf, fun a ha => ?_⟩
  have hZ : ind R {i | a i = 0}ᶜ ∈ Q := mem_nilGerm.1 ha
  have : a = a * ind R {i | a i = 0}ᶜ := by
    funext i
    by_cases h : a i = 0 <;> simp [ind, h]
  rw [this]
  exact Q.mul_mem_left _ hZ

variable {ι : Type u} (U : Ultrafilter ι) (A : ι → Type u) [∀ i, CommRing (A i)]
  [∀ i, IsDomain (A i)] [∀ i, IsPrincipalIdealRing (A i)]

omit [∀ i, IsDomain (A i)] in
/-- **An ultraproduct of PIDs is Bézout**: the gcd identities hold coordinatewise. -/
theorem isBezout_UP : IsBezout (UP U A) := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : ∀ i, ∃ d u v s t : A i, a i = u * d ∧ c i = v * d ∧ s * a i + t * c i = d := fun i => by
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a i, c i})).principal
    have ha : a i ∈ Ideal.span {d} := by
      change a i ∈ Submodule.span (A i) {d}
      rw [← hd]; exact Ideal.subset_span (by simp)
    have hc : c i ∈ Ideal.span {d} := by
      change c i ∈ Submodule.span (A i) {d}
      rw [← hd]; exact Ideal.subset_span (by simp)
    have hdd : d ∈ Ideal.span {a i, c i} := hd ▸ Ideal.mem_span_singleton_self d
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hc
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hdd
    exact ⟨d, u, v, s, t, hu.symm, hv.symm, hst⟩
  choose d u v s t hu hv hst using h
  refine ⟨Ideal.Quotient.mk _ d, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ u, ?_⟩,
      Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ v, ?_⟩⟩
    · rw [← map_mul]; congr 1; funext i; exact (hu i).symm
    · rw [← map_mul]; congr 1; funext i; exact (hv i).symm
  · change Ideal.span {Ideal.Quotient.mk _ d} ≤ _
    rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_span_pair.2 ⟨Ideal.Quotient.mk _ s, Ideal.Quotient.mk _ t, ?_⟩
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    funext i
    exact hst i

/-- Bézout domains are Prüfer (finitely generated ideals are principal, hence free). -/
theorem isPrufer_of_isBezout (D : Type u) [CommRing D] [IsDomain D] [IsBezout D] : IsPrufer D := by
  intro I hI
  rcases eq_or_ne I ⊥ with rfl | h0
  · infer_instance
  have : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
  have : Module.Free D I := Module.Free.of_equiv (Ideal.isoBaseOfIsPrincipal h0)
  infer_instance

variable [∀ i, CharZero (A i)]

/-- **An ultraproduct of characteristic-zero PIDs is universally Japanese.** -/
theorem P_139_UP : P_139 (UP U A) := by
  have := isBezout_UP U A
  refine ⟨⟨⟨mul_comm⟩⟩, fun B _ _ hft hdom => ?_⟩
  exact T100336.isJapanese_of_finiteType_of_prufer (isPrufer_of_isBezout _) (isJapanese U A) hft

/-- **A product of characteristic-zero PIDs is universally Japanese.** -/
theorem P_139_pi : P_139 (∀ i, A i) := by
  refine P_139_of_forall_isPrime_exists_quotient fun Q hQ => ?_
  obtain ⟨U, hU⟩ := exists_nilGerm_le Q
  exact ⟨_, hU, P_139_UP U A⟩

end UltraN2

end DartLean
