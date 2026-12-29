module

public import GSH.Mixed.Calendar

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}



namespace Journal
variable {π : Journal α M D d} {P : Line} {i j r s : Nat}

def gen (P : Line) (π : Journal α M D d) (i : Nat) : Bool :=
  decide (Paid π (Turn (route P π) i))

def recollect (P : Line) (π : Journal α M D d) (h : Nat → Nat → Option Nat) :
    Nat → Nat → Option Nat
  | i,0 => some (Turn (route P π) i)
  | 0,a+1 => h 0 (a+1)
  | i+1,a+1 => if gen P π (i+1) then h (i+1) (a+1) else recollect P π h i a

def path (P : Line) (π : Journal α M D d) (ok : 0<count (route P π))
    (history : Nat → Nat → Option Nat) : Path P where
  last := count (route P π)-1
  time := Turn (route P π)
  live i e := (live (P:=route P π) (i:=i)).mp (by omega)
  atSite i e := on_site (P:=route P π) (by omega)
  general := gen P π
  growing i _ := (route P π).chart.strict_time (Nat.lt_succ_self i) _
  upper i e := route_earlier (π:=π) ((live (P:=route P π) (i:=i)).mp (by omega))
  complete i e no := route_same (π:=π) ((live (P:=route P π) (i:=i)).mp (by omega))
    (of_decide_eq_false no)

  floor := barrier (gen P π)
  feasible _ _ := barrier_le
  restrict _ _ := barrier_next
  drop _ _ yes := barrier_mark yes
  recent := recollect P π history
  newest _ _ := by rw [recollect]
  older i _ no a := by rw [recollect,no,ite_eq_right (by decide)]

namespace path
variable {ok : 0<count (route P π)} {history : Nat → Nat → Option Nat}

theorem inside : i≤(path P π ok history).last ↔ i<count (route P π) := by
  change i≤count _ -1 ↔ _
  omega

theorem visits (q : i≤(path P π ok history).last) :
    Attend (route P π) ((path P π ok history).time i) :=
  attend_iff.mpr ⟨i,inside.mp q,rfl⟩

theorem counts (q : i≤(path P π ok history).last) :
    block (route P π) ((path P π ok history).time i)=i+1 :=
  turn_block (inside.mp q)

theorem marked : (path P π ok history).general i ↔ Paid π ((path P π ok history).time i) :=
  iff_of_eq decide_eq_true_eq

theorem identifies : Attend (route P π) i ↔
    ∃ j,j≤(path P π ok history).last ∧ (path P π ok history).time j=i := by
  simp only [attend_iff,inside];rfl

end path
end Journal
end
end GSH.Mixed.Cold

