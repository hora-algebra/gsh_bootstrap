module

public import GSH.Beacon.Ports

@[expose] public section

/-! Unilateral parts of §19.6. At an actual contact the spare
indices on opposite sides, and even those of different kinds
of address, are permitted to differ. -/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {T : Tables p} {n : Nat} {P k a b c δ : Int}

namespace Ports
variable (D : Ports T n)

structure West (a c : Int) (W : Back p → Prop) (s : Fin n) (j : D.W.Mark) : Prop where
  exactX : D.W.hitX (c-a) (T.west c W) s
  exactY : D.W.hitY (c-a) j

structure East (b c : Int) (Z : Ahead p → Prop) (M : Int → Prop) (s : Fin n)
    (j : D.E.Mark) : Prop where
  exactX : D.E.hitX (b-c) (T.east c Z) s
  exactY : ∃ t, Next M c t ∧ D.E.hitY (t-c) j

structure Request where
  normal : Int
  future : D.E.Mark
  prior : D.W.Mark

def placed (q : D.Request) (M : Int → Prop) (c : Int) :=
  c%D.plain=q.normal%D.plain ∧ ∃ t, Next M c t ∧ D.E.hitY (t-c) q.future

def predicts (q : D.Request) (c : Int) (earlier later : Int → Prop) :=
  (∀ r, earlier r → q.prior.1.sees (c-r)) ∧
  (∀ r, later r → q.future.1.sees (r-c))

theorem request (t a b : Int) (W : Back p → Prop) (Z : Ahead p → Prop)
    {earlier later : Int → Prop} (past : Mix.Small earlier p.B)
    (next : Mix.Small later p.B) (s : Fin n) :
    ∃ q : D.Request, q.prior.2=s ∧ q.future.2=s ∧
      ∀ M c, D.placed q M c → c%T.total=t%T.total ∧
        D.West a c W s q.prior ∧ D.East b c Z M s q.future ∧ D.predicts q c earlier later := by
  let F := T.west t W
  let G := T.east t Z
  let x := D.W.X.addr (F,s)
  let y := D.E.X.addr (G,s)
  let i : D.W.Mark := (View.take D.W.X.big past (fun r => x+a-r),s)
  let j : D.E.Mark := (View.take D.E.X.big next (fun r => r-(b-y)),s)
  obtain ⟨e,ok⟩ := D.fixed t a b F G s i
  refine ⟨⟨e,j,i⟩,rfl,rfl,?_⟩
  rintro M c ⟨d,h⟩
  obtain ⟨f,g,l,r⟩ := ok c d
  have fixed := T.fixed f
  refine ⟨f,⟨?_,l⟩,⟨?_,h⟩,?_,?_⟩
  · rw [fixed.1]; exact g
  · rw [fixed.2]; exact r
  · intro w hw
    apply View.taken D.W.X.big past _ hw
    have u := congr_add (u:=a) g.congr rfl
    rw [Int.sub_add_cancel] at u
    exact congr_sub u rfl
  · intro w hw
    apply View.taken D.E.X.big next _ hw
    have u := congr_sub (x:=b) rfl r.congr
    rw [show b-(b-c)=c by omega] at u
    exact congr_sub rfl u

theorem program (r : Range p) (small : r.Limited) (a b : Int)
    (W : Back p → Prop) (Z : Ahead p → Prop)
    {earlier later : Int → Prop} (past : Mix.Small earlier p.B)
    (next : Mix.Small later p.B) :
    ∃ x z v, r.openTest T a x ∧ r.closeTest T b z v ∧
      ∃ f : Fin n → D.Request, ∀ s, (f s).prior.2=s ∧ (f s).future.2=s ∧
        ∀ M c, D.placed (f s) M c → r.left T c ∧ r.right T c ∧
          D.West a c W s (f s).prior ∧ D.East b c Z M s (f s).future ∧
          D.predicts (f s) c earlier later := by
  obtain ⟨x,z,v,t,op,cl,atCut⟩ := r.simultaneous T small a b
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice (D.request t a b W Z past next)
  refine ⟨x,z,v,op,cl,f,fun s => ⟨(ok s).1,(ok s).2.1,?_⟩⟩
  intro M c hit
  obtain ⟨e,rest⟩ := (ok s).2.2 _ _ hit
  exact ⟨(atCut c e).1,(atCut c e).2,rest⟩

end Ports

end
end GSH.Beacon
