module

public import GSH.Survey.Route
public import GSH.Mixed.Geom.SmoothPrompt

@[expose] public section

/-! Any total arithmetic lookup on these readings gives a
regular board whose calls and directed points meet the
strong prefix requirement. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
variable {X : Type} {m : Int} {cap : Nat}
open Dispatch
variable (J : Reading F X)

structure Policy {A M V : Type} {T : Action A M V} {p : Param}
    (K : Dispatch.Service T p) (s : GSH.Sites.Scale) (g : RawScale) (X H : Type) where
  names : Listed H
  route : H → Route s g
  n : Nat
  cap : Nat
  m : Int
  thin : n≤50000000*s.R
  pos : 0<m
  decide : Input A M X s g → Station.Calls p M V H K.n

variable (B : Policy K s g X H)

def board : Board K H Y g.d where
  calls := fun t i => B.decide (J.input B.n B.cap B.m t i)
  finite := (J.regular_input B.n B.cap B.m B.pos).map B.decide
  path := fun t i h => path (T:=T) (R:=R) t i (B.route h)
  forward := fun _ _ _ => forward _ _ _
  bound := Arc.families B.names (fun _ => path_arc (F:=F) _)

theorem prompt (S : Dispatch.Station K P) (laws : Laws T) :
    F.SmoothPrompt S (board J B) := by
  apply Almanac.smooth_of_calls _ laws
  · intro t u i h
    exact congrArg B.decide (J.input_eq B.n B.cap B.m B.thin h)
  intro t u i v h _
  exact Or.inl (path_eq h _)

theorem path_far (v : Departure T R t i b q r) {u : Seed s g}
    {z : H} (go : (B.route z).start=some u) (start : b=u.1.val)
    (period : q=u.2.val+1) :
    (board J B).path t i z=max i (r+(B.route z).offset:Int).toNat := by
  subst b;subst q
  simp only [board,path,go,far_at v]

theorem path_near (t : Tape A M Y g.d) (i : Nat) {z : H}
    (go : (B.route z).start=none) :
    (board J B).path t i z=max i (i+(B.route z).offset:Int).toNat := by
  simp only [board,path,go]

end
end GSH.Survey
