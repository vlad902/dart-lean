module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer

@[expose] public section

universe u

namespace DartLean

open UCPrufer

/-- **Arithmetical rings are locally chain rings.** If the ideal lattice of `R` is distributive,
then for every prime `q` and all `a, b` one divides the other after multiplying by an element
outside `q`.  From `(a) ⊆ (b) + (a - b)` and distributivity, `a = x b + y (a - b)` with
`y (a - b) ∈ (a)`; then `(1 - y) a = (x - y) b` and `y b ∈ (a)`, and one of `1 - y`, `y` is
outside `q`. -/
theorem locallyChain_of_distrib {R : Type u} [CommRing R]
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (q : Ideal R) [hq : q.IsPrime] :
    LocallyChain q := by
  intro a b
  have ha : a ∈ Ideal.span {a} ⊓ (Ideal.span {b} ⊔ Ideal.span {a - b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have := Ideal.add_mem (Ideal.span {b} ⊔ Ideal.span {a - b})
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self b))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (a - b)))
    simpa using this
  rw [h] at ha
  obtain ⟨u, ⟨-, hub⟩, v, ⟨hva, hvab⟩, huv⟩ := Submodule.mem_sup.mp ha
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hub
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hvab
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hva
  by_cases hy : 1 - y ∈ q
  · have hy' : y ∉ q := fun h' => one_notMem q (by simpa using q.add_mem hy h')
    exact ⟨y, hy', y - t, Or.inr (by linear_combination ht)⟩
  · exact ⟨1 - y, hy, x - y, Or.inl (by linear_combination -huv)⟩

variable {R : Type u} [Ring R]

/-- The finite-dimensional form of **T_100398**, generalized to arithmetical rings: a commutative
ring with distributive ideal lattice (`P_159`) of finite classical Krull dimension is universally
catenary. -/
theorem T_100398_lt_top (h : P_159 R ∧ ringClassicalKrullDim R < ⊤) : P_132 R := by
  obtain ⟨⟨hc, hdist⟩, hdim⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  exact ⟨hc, isUniversallyCatenaryRing_of_locallyChain hdim fun q _ =>
    locallyChain_of_distrib hdist q⟩

/-- **T_100398**: an arithmetical ring of finite classical Krull dimension is universally
catenary.  No LOG row can say "finite dimension", so `T_100398` has no `LOG.yaml`; its rows are
the instances `T_100398_2` (`T_100398/LOG_2.yaml`, dimension `1`) and `T_100398_3`
(`T_100398/LOG_3.yaml`, dimension `2`).

**Source of the original entry** (Prüfer domains): A. Bouvier, D. E. Dobbs, M. Fontana,
*Universally catenarian integral domains*, Adv. Math. 72 (1988) 211–238, Introduction p. 212 and
Theorem 6.2, (4) ⟹ (1), p. 226 (LFD Prüfer domains are universally catenarian), attributed there
to S. Malik, J. L. Mott, *Strong S-domains*, J. Pure Appl. Algebra 28 (1983) 249–264, and
A. Bouvier, M. Fontana, LNM 1146 (1985) 340–354, Thm 1.2.

**Generalization beyond the source.** The entry was stated for Prüfer domains (`P_112`); the
theorem here is for arithmetical rings (`P_159`, not necessarily domains), and for every `k : ℕ`.
BDF and its references only treat domains.  The proof is our own: arithmetical ⟹ every `R_q` is a
chain ring (`locallyChain_of_distrib`), and finite-dimensional locally-chain rings are universally
catenary (`UCPrufer.isUniversallyCatenaryRing_of_locallyChain`: height plus
transcendence-degree grading, Zariski's Main Theorem).  The Prüfer form is `T_100398_prufer`. -/
@[dart_ring_theorem]
theorem T_100398 : P_159 R ∧ ringClassicalKrullDim R ≠ ⊤ → P_132 R :=
  fun ⟨h, hdim⟩ => T_100398_lt_top ⟨h, lt_top_iff_ne_top.mpr hdim⟩

/-- **T_100398**, row `T_100398/LOG_2.yaml`: an arithmetical ring of classical Krull dimension `1`
is universally catenary. -/
@[dart_ring_theorem]
theorem T_100398_2 : P_159 R ∧ ringClassicalKrullDim R = 1 → P_132 R :=
  fun ⟨h, hdim⟩ => T_100398 ⟨h, by rw [hdim]; decide⟩

/-- **T_100398**, row `T_100398/LOG_3.yaml`: an arithmetical ring of classical Krull dimension `2`
is universally catenary. -/
@[dart_ring_theorem]
theorem T_100398_3 : P_159 R ∧ ringClassicalKrullDim R = 2 → P_132 R :=
  fun ⟨h, hdim⟩ => T_100398 ⟨h, by rw [hdim]; decide⟩

/-- The original **T_100398** statement: a Prüfer domain of classical Krull dimension `k` is
universally catenary. -/
theorem T_100398_prufer (k : ℕ) (h : P_112 R ∧ ringClassicalKrullDim R = k) : P_132 R := by
  obtain ⟨⟨hc, hd, hpr⟩, hdim⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  exact ⟨hc, isUniversallyCatenaryRing_of_prufer hpr
    (hdim ▸ WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top k))⟩

end DartLean
