module

public import GSH.Mixed.LocalCharge

@[expose] public section

/-!
Transport through an arbitrary assigned prefix. The prefix
need not end at the boundary of an episode.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J P : Type} {d : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d) (W : Preset α M D P d)
variable {s : Task α M D P U d} {a : Tape K}
variable {t x y : Geom.Tape α M D d} {i n : Nat}

theorem votes (h : s.front.bare=x++y) (r : Option (Nat × GSH.Pay.Answer K U)) :
    (G.output (G.current ⟨s,a⟩) ((G.opened s).prefixUsed++x) y r).larger =
      (G.desk W).event T ⟨s,a⟩ x.length (decide (y=[]))
        (r.map (GSH.Pay.push (fun _ => Sum.inl))) := by
  have l := G.exact_load (a:=a) h
  have f := G.ask W (a:=a) h
  cases r with
  | none =>
    simp only [output,Stroke.larger,idle,Desk.event,Option.map_none,decide_eq_true_eq]
    rw [l,f]
    rfl
  | some pair =>
    obtain ⟨i,v⟩ := pair
    simp only [output,Stroke.larger,remedy,Desk.event,Option.map_some,GSH.Pay.push]
    rw [l,f]
    rw [show (G.desk W).origin ⟨s,a⟩ i (v.rename Sum.inl)=renew (restart p.L v)
      by exact congrArg renew (G.undo v)]
    simp only [G.ends W,apply_ite,Option.map_none,Option.map_some]
    rfl

theorem reads (h : G.sound ⟨s,a⟩) :
    (G.desk W).Reads T G.round.restored ⟨s,a⟩ (G.previous ⟨s,a⟩) := by
  intro x y full pos
  have positive : 0<x.length := Nat.pos_of_ne_zero (fun m => pos (List.eq_nil_of_length_eq_zero m))
  change (G.output (G.current ⟨s,a⟩) ((G.opened s).prefixUsed++x) y
      (G.focus (G.current ⟨s,a⟩) ((G.opened s).prefixUsed++x++y)
        ((G.opened s).prefixUsed++x).length)).larger=_
  have k : (G.opened s).prefixUsed++x++y=G.context s := by
    unfold context
    rw [full,List.append_assoc]
  rw [k,List.length_append,Desk.site,G.calculate W h _ positive]
  exact G.votes W full _

end
end GSH.Mixed.Hot.Agenda

