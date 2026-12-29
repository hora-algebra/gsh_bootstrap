module

public import GSH.Mixed.Stroke

@[expose] public section

/-!
Removing an ordinary payment prefix does not change which
seal closes the current segment. The external assignment need
not be part of any pre-seal query.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Rules
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K : Type} {d : Nat}
variable (F : Rules α M D P U I K V d) (T : Action α M V)
variable {s : State α M D P U d} {a : GSH.Pay.Tape K} {i : I} {v : GSH.Pay.Answer K U}

def beforeStop (s : State α M D P U d) (i : I) :=
  s.front.bare.drop ((F.page s).pos i)

theorem between (win : F.localChoice s a=some (i,v)) :
    s.front.bare=Wire.bare (F.frontCut s i)++F.beforeStop s i := by
  rw [F.inside win]
  unfold beforeStop
  simp only [Wire.bare,Geom.Tape.mapPayload,List.map_take,List.take_append_drop]

theorem nonempty (win : F.localChoice s a=some (i,v)) :
    Wire.bare (F.frontCut s i)≠[] := by
  intro eq
  have e := congrArg List.length eq
  rw [Wire.bare_length,F.inside win,List.length_take,List.length_nil] at e
  have := F.pos (F.local_valid win)
  omega

theorem segment (win : F.localChoice s a=some (i,v)) (plain : ¬(F.page s).ends i) :
    (F.issue T s i v).state.front.bare=F.beforeStop s i := by
  have eq : s.front=F.frontCut s i++(F.issue T s i v).state.front := by
    unfold State.front
    have h := Geom.Tape.clear (F.ordinary win plain) (F.issue T s i v).state.unread
    rw [F.future T win] at h
    exact congrArg Prod.fst h
  have b := F.between win
  conv at b => lhs; rw [eq,Wire.bare_append]
  exact List.append_cancel_left b

end
end GSH.Mixed.Hot.Rules
