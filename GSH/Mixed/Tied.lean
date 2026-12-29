module

public import GSH.Mixed.Oriented

@[expose] public section

/-!
The origin reached by the first payment, with the exact
retained cache, is a genuine ordinary origin. In particular
the stored pending prefix is consumed only at that payment.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J P : Type} {d L : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d) (W : Preset α M D P d)
variable {s : Task α M D P U d} {a : Tape K}
variable {t x y : Geom.Tape α M D d} {i n : Nat}
variable {v : GSH.Pay.Answer K (Root α M D U d)}

theorem recovering (h : G.sound ⟨s,a⟩)
    (k : (G.real W).localChoice s a=some (i,v)) :
    ∃ u, G.focus (G.current ⟨s,a⟩) (G.context s)
        ((G.opened s).prefixUsed.length+((G.real W).page s).pos i)=some (i,u) ∧
      u.rename Sum.inl=v := by
  have result := (G.desk W).hit k
  rw [G.calculate W h _ ((G.real W).pos ((G.real W).local_valid k)).1] at result
  obtain ⟨⟨_,u⟩,e,r⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨rfl,w⟩ := Prod.mk.inj r
  exact ⟨u,e,w⟩

def grounded (m : TaskSeat α M D P U K d) (q : Entry p.L K U) :=
  G.sound m ∧ G.previous m=renew q ∧ Geom.Tape.seals (G.opened m.state).prefixUsed=0

theorem ordinary {u : U} {b : Tape K}
    (h : Register.Faithful G.target p.L b)
    (k : s.origin=.inl u) :
    G.grounded ⟨s,b⟩ (u,Register.capture p.L b) := by
  unfold grounded sound previous current opened reserve
  dsimp only
  rw [k]
  exact ⟨h,rfl,rfl⟩

theorem issued (h : G.sound ⟨s,a⟩)
    (k : (G.real W).localChoice s a=some (i,v)) (o : ¬ ((G.real W).page s).ends i) :
    G.grounded ((G.real W).issue T s i v) (G.received v) := by
  obtain ⟨u,result,rfl⟩ := G.recovering W h k
  have next (u : U) :
      ((G.real W).later s i (Sum.inl u)).origin=.inl u := by
    rw [Rules.later,ite_eq_right o]
  rw [G.undo]
  cases u with
  | next u b => exact G.ordinary (G.carry result) (next u)
  | stop u => exact G.ordinary (Register.clear _ _) (next u)

def Tied (L : Nat) (m : TaskSeat α M D P U K d) (w : Geom.Tape α M D d)
    (q : Resume (Geom.Symbol α M D d) (Entry p.L K U)) :=
  Segment L (w++m.state.front.bare) ∧ G.sound m ∧ G.previous m=q ∧
    Geom.Tape.seals (G.opened m.state).prefixUsed=0

theorem continued {q : Resume (Geom.Symbol α M D d) (Entry p.L K U)}
    (h : G.Tied L ⟨s,a⟩ x q) (k : (G.real W).localChoice s a=some (i,v))
    (o : ¬ ((G.real W).page s).ends i) :

    G.Tied L ((G.real W).issue T s i v) (x++Wire.bare ((G.real W).frontCut s i))
      ((G.desk W).origin ⟨s,a⟩ i v) := by
  refine ⟨?_,G.issued W h.2.1 k o⟩
  rw [List.append_assoc,(G.real W).segment T k o]
  rw [←(G.real W).between k]
  exact h.1

theorem empty {q : Resume (Geom.Symbol α M D d) (Entry p.L K U)}
    (h : G.Tied L ⟨s,a⟩ x q) (e : s.front.bare=[]) :
    ((G.real W).page s).closing=T.zero := by
  change (G.poll (G.opened s).body (G.context s)).defaultCharge=_
  exact G.clear _ _ (by rw [context,e,List.append_nil];exact h.2.2.2)
end
end GSH.Mixed.Hot.Agenda

