module

public import GSH.Stages.Disagreement

@[expose] public section

/-!
For each reserved bin construct one *arbitrary* otherwise valid realization
of a given word. No permission from a passive stage is used yet.
-/

set_option autoImplicit false
namespace GSH.Stages.Tower
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    (a : Tower E D δ k c)

def project (i : Fin s) (j : Pos a.p) : Option (a.p i).I :=
  if e : j.1=i then some (e ▸ j.2) else none

def put (i : Fin s) (x : Vec (a.p i).I) (u : a.X) : a.X :=
  fun j => if e : j.1=i then x (e ▸ j.2) else u j

theorem at_same (i : Fin s) (x : Vec (a.p i).I) (u : a.X) :
    block (a.put i x u) i=x := by
  funext j
  simp [block,put]

theorem at_other (i : Fin s) (x : Vec (a.p i).I) (u : a.X) (j : Pos a.p)
    (e : j.1≠i) : a.put i x u j=u j := by
  simp [put,e]

variable {a} {i : Fin s} {x y : Vec (a.p i).I} {z : a.X}

theorem put_sum (ok : valSum x y=block z i) :
    valSum (a.put i x (fun _ => 0)) (a.put i y z)=z := by
  funext j
  rcases j with ⟨v,j⟩
  by_cases t : v=i
  · subst v
    have f := congrFun ok j
    simp only [valSum,block] at f
    simpa [valSum,put] using f
  · simp [valSum,put,t]

theorem fixed {t : (a.p i).T} {js : List (Pos a.p)}
    (h : ∀ j ∈ js.filterMap (a.project i),
      ∀ x', (a.stage i).L t x' → x' j=x j) :
    ∀ j ∈ js, ∀ x', a.L ⟨i,t⟩ x' → x' j=a.put i x (fun _ => 0) j := by
  rintro ⟨v,j⟩ mem x' good
  by_cases eq : v=i
  · subst v
    have hit : j∈js.filterMap (a.project i) :=
      List.mem_filterMap.mpr ⟨_,mem,by simp [project]⟩
    have value := h j hit _ good.1
    simpa [block,put] using value
  · rw [at_other _ _ _ _ _ eq]
    exact good.2.2 _ eq

/-- The only missing requirement is the passive veto. -/
def Provisional (z : a.X) (js : List (Pos a.p)) (i : Fin s)
    (e : E i) (u : D i (past a.p i)) (v : Fin c) (r : Bin s) (t : (a.p i).T) :=
  ((a.stage i).lab t).1=e ∧ (a.stage i).aux t=u ∧ (a.stage i).copy t=v ∧
  (a.stage i).bin t=r ∧ a.point i z=(a.stage i).ext t ∧
  a.read z=a.claim ⟨i,t⟩ ∧ omits (a.fallback z) (a.label ⟨i,t⟩) ∧
  ∃ x y, a.L ⟨i,t⟩ x ∧ (a.stage i).R t (block y i) ∧
    a.h.cyc.right (a.label ⟨i,t⟩) (a.total y) ∧
    (∀ j : Pos a.p, j.1≠i → Digit ((base a.p).B j) (y j)) ∧ valSum x y=z ∧
    ∀ j ∈ js, ∀ x', a.L ⟨i,t⟩ x' → x' j=x j

theorem candidates (ok : ∀ j, Digit ((base a.p).B j) (z j))
    (i : Fin s) (e : E i) (u : D i (past a.p i)) (v : Fin c)
    (js : List (Pos a.p)) (short : js.length≤k) (r : Bin s) :
    ∃ t, Provisional z js i e u v r t := by
  let slots := js.filterMap (a.project i)
  have len : slots.length≤k := Nat.le_trans (List.length_filterMap_le ..) short
  obtain ⟨t,x,y,lab,data,copy,bin,cl,ext,ll,rr,om,left,right,eq,fix⟩ :=
    (a.stage i).cover (block z i) (fun j => ok ⟨i,j⟩)
      e u v r (a.read z) (a.point i z) (a.total z) slots len
  let X := a.put i x fun _ => 0
  let Y := a.put i y z
  have sum : valSum X Y=z := put_sum eq
  have g : a.L ⟨i,t⟩ X := by
    refine ⟨?_,ll,fun j n => a.at_other _ _ _ j n⟩
    change (a.stage i).L t (block X i)
    rw [show X=a.put i x (fun _ => 0) from rfl,at_same]
    exact left
  refine ⟨t,lab,data,copy,bin,ext.symm,cl.symm,om,X,Y,g,?_,?_,?_,sum,fixed fix⟩
  · rw [show Y=a.put i y z from rfl,at_same]
    exact right
  · have add := total_add (a:=a) X Y
    rw [sum,total_left g] at add
    change a.total z=(a.stage i).anchor t+a.total Y at add
    rw [show a.total Y=a.total z-(a.stage i).anchor t by omega]
    exact rr
  · intro j n
    rw [show Y=a.put i y z from rfl,at_other _ _ _ _ _ n]
    exact ok _

end GSH.Stages.Tower
