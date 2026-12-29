module

public import GSH.Mixed.Tally

@[expose] public section

/-!
Reachable episode starts and a common uncommitted prefix.
The observation at the first possible payment is enough to
synchronize all later calculations on that prefix. Nothing is
required of the comparison fields at a nonarrival inside a
still undeclared long interval.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J : Type} {d L : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)
variable {q r : Entry p.L K U} {w t x y z : Geom.Tape α M D d}
  {b i : Nat} {v : GSH.Pay.Answer K U}

def Quiet (q : Entry p.L K U) (t : Geom.Tape α M D d) (x : Nat) :=
  ∀ i, i<x → G.focus q t i=none

def Terminal (q : Entry p.L K U) (t : Geom.Tape α M D d) (i : Nat) :=
  ((G.poll q.1 t).request i).order.command.mode=Mode.terminalV

inductive Born (G : Agenda T p D K U J d) (L : Nat) :
    Geom.Tape α M D d → Geom.Tape α M D d → Entry p.L K U → Prop where
  | start {t : Geom.Tape α M D d} : Segment L t → Born G L [] t G.seat
  | application {w x t : Geom.Tape α M D d} {q : Entry p.L K U} {i : Nat}
      {v : GSH.Pay.Answer K U} : Born G L w (x++t) q →
      G.Quiet q (x++t) x.length →
      G.focus q (x++t) x.length=some (i,v) →
      ¬G.Terminal q (x++t) i →
      Born G L (w++x) t (restart p.L v)

structure Common (L : Nat) (w x y z : Geom.Tape α M D d)
    (q : Entry p.L K U) : Prop where
  left : G.Born L w (x++y) q
  right : G.Born L w (x++z) q
  different : y≠z

  present : x≠[]
  first : G.Quiet q (x++y) x.length
  second : G.Quiet q (x++z) x.length

def Synchronized (L : Nat) :=
  ∀ ⦃w x y z q⦄, G.Common L w x y z q →
    let B := G.poll q.1 (x++y)
    let F := G.poll q.1 (x++z)
    ∀ i, B.atPoint G.times G.table i x.length →
      B.Shared F G.times G.table p.L (G.fresh q) (G.fresh q) x.length

variable {G}

theorem Born.one (h : G.Born L w t q) : One t := by
  induction h with
  | start h => exact h.2
  | @application w x t q i v _ _ _ _ ih =>
    rintro ⟨u,b,rfl,pos,n⟩
    exact ih ⟨x++u,b,(List.append_assoc _ _ _).symm,by rw [Geom.Tape.seals_append];omega,n⟩

theorem Born.segment (h : G.Born L w t q) : Segment L (w++t) := by
  induction h with
  | start h => exact h
  | application _ _ _ _ ih => rw [List.append_assoc];exact ih

theorem Quiet.extend (h : G.Quiet q t b) (miss : G.focus q t b=none) :
    G.Quiet q t (b+1) := by
  intro i f
  by_cases e : i=b
  · exact e.symm ▸ miss
  exact h i (by omega)

theorem Quiet.initial (G : Agenda T p D K U J d) (q : Entry p.L K U) (t : Geom.Tape α M D d) :
    G.Quiet q t 1 := by
  intro i e
  cases h : G.focus q t i with
  | none => rfl
  | some a =>
    obtain ⟨j,k⟩ := a
    have := (G.position h).1
    omega

theorem Common.symm (h : G.Common L w x y z q) : G.Common L w x z y q :=

  ⟨h.right,h.left,Ne.symm h.different,h.present,h.second,h.first⟩

theorem Common.clear (h : G.Common L w x y z q) : Geom.Tape.seals x=0 := by
  apply Classical.byContradiction
  intro s
  exact h.different ((Classical.byContradiction (fun n => h.left.one ⟨x,y,rfl,s,n⟩) : y=[]).trans
    (Classical.byContradiction fun n => h.right.one ⟨x,z,rfl,s,n⟩ : z=[]).symm)

theorem Common.idle (h : G.Common L w x y z q) : G.idle q x y=T.zero := by
  unfold Agenda.idle
  split
  · next e => rw [e,List.append_nil];exact G.clear _ x h.clear
  · rfl

theorem Common.ordinary (h : G.Common L w x y z q)
    (m : (G.poll q.1 (x++y)).atPoint G.times G.table i x.length) :
    ¬ G.Terminal q (x++y) i := by
  intro terminal
  obtain ⟨_,_,last⟩ := G.placed q.1 (x++y) i m.1
  have u : ((G.poll q.1 (x++y)).request i).pos=(x++y).length ∧ Geom.Tape.Through (x++y) := by
    rw [ite_eq_left (show ((G.poll q.1 (x++y)).page G.times G.table).ends i from terminal)] at last
    exact last
  have a := m.2
  rw [a,List.length_append] at u
  have b : y=[] := List.eq_nil_of_length_eq_zero (by omega)
  have k := u.2.count
  rw [b,List.append_nil,h.clear] at k
  contradiction

theorem Common.transfer (h : G.Common L w x y z q) (s : G.Synchronized L)
    (k : G.focus q (x++y) x.length=some (i,v)) :
    G.focus q (x++z) x.length=some (i,v) ∧
    ((G.poll q.1 (x++y)).request i).correction=((G.poll q.1 (x++z)).request i).correction := by
  obtain ⟨due,win,read⟩ := G.payment.mp k
  have obs := s h i due
  obtain ⟨l,r⟩ := obs.age i due
  have time := (G.poll _ _).opening _ _ due l
  have next := (obs.rank i).mp due
  have other := (G.poll _ _).opening _ _ next r
  have eq := (obs.known.shared G.table).determined time other (obs.general i due)
  exact ⟨G.payment.mpr ⟨next,eq.mp win,(obs.access i due).run.symm.trans read⟩,obs.cost i due⟩

theorem Common.miss (h : G.Common L w x y z q) (s : G.Synchronized L)
    (k : G.focus q (x++y) x.length=none) : G.focus q (x++z) x.length=none := by
  cases e : G.focus q (x++z) x.length with
  | none => rfl
  | some a =>
    obtain ⟨i,v⟩ := a
    have := (h.symm.transfer s e).1
    rw [k] at this
    contradiction

end
end GSH.Mixed.Hot.Agenda

