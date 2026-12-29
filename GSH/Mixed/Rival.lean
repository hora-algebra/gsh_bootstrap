module

public import GSH.Mixed.Attend

@[expose] public section

/-!
Prefix comparisons of one possible arrival. Unused launch names
can differ on continuations. For the active names it suffices to
transport individual comparisons, pending cache access and the
current numerical data.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Desk
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d} (B : Desk F Q J)

def Active (m : Seat α M D P U K d) (b : Nat) (i : I) :=
  (F.board m.state).active i (B.time m.state b)

/-- Used only off a seal. The charges may also be supplied by a
table of the remaining numerical products. -/
structure Rival (m n : Seat α M D P U K d) (b : Nat) (i j : I) : Prop where
  target : B.Active n b j
  opposition : (F.board m.state).E.Wins i ↔ (F.board n.state).E.Wins j
  access : Offer.Same F.limits m.tape n.tape ((F.board m.state).action i)
    ((F.board n.state).action j)
  amount : (F.page m.state).correction i=(F.page n.state).correction j

def Shared (m n : Seat α M D P U K d) (b : Nat) :=
  ∀ i, B.Active m b i → ∃ j, B.Rival m n b i j

variable {B} {m n : Seat α M D P U K d} {b lag : Nat}

theorem Shared.of_site (same : B.time m.state b=B.time n.state b)
    (site : SharedSite F.limits (F.board m.state) (F.board n.state)
      m.tape n.tape (B.time m.state b) lag)
    (cost : ∀ i, B.Active m b i → (F.page m.state).correction i=(F.page n.state).correction i) :
    B.Shared m n b := by
  intro i h
  obtain ⟨l,r⟩ := site.timing i h
  refine ⟨i,?_,site.knows.determined l r (site.general i h),site.material i h,cost i h⟩
  unfold Active
  rw [←same]
  exact (site.rank i).mp h

theorem Shared.hit (share : B.Shared m n b) {i : I} {v : GSH.Pay.Answer K U}
    (first : B.focus m b=some (i,v)) : ∃ j,
    B.focus n b=some (j,v) ∧ (F.page m.state).correction i=(F.page n.state).correction j := by
  obtain ⟨a,w,r⟩ := (F.board m.state).local_iff.mp first
  obtain ⟨j,g⟩ := share i a
  exact ⟨j,(F.board n.state).local_iff.mpr ⟨g.target,g.opposition.mp w,g.access.run.symm.trans r⟩,
    g.amount⟩

theorem Shared.silent (share : B.Shared n m b) (empty : B.focus m b=none) :
    B.focus n b=none := by
  cases h : B.focus n b with
  | none => rfl
  | some u =>
    obtain ⟨j,r⟩ := u
    obtain ⟨_,y,_⟩ := share.hit h
    rw [empty] at y
    contradiction

end
end GSH.Mixed.Hot.Desk
