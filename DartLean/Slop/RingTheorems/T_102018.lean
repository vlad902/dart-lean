module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_102026

/-! # Right duo and ACC on principal left ideals imply left quasi-duo -/

@[expose] public section

namespace DartLean

/-- A right duo ring with ACC on principal left ideals is left quasi-duo. A maximal
left ideal that is not two-sided yields a strictly ascending sequence of principal
left ideals via the same cuts used for the hereditary case. -/
@[dart_ring_theorem]
theorem T_102018 {R : Type*} [Ring R] : P_84.right R ∧ P_88.left R → P_96.left R := by
  rintro ⟨hduo, hacc⟩
  by_contra hqd
  obtain ⟨r, hr, _⟩ := DuoHereditary.exists_strictMono_nonprojective_chain hduo hqd
  let f : ℕ →o {I : Ideal R // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {r n}, ⟨r n, rfl⟩⟩, hr.monotone⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition'.mp hacc f
  exact (hn (n + 1) (Nat.le_succ n)) (hr (Nat.lt_succ_self n))

end DartLean
