module

public import GSH.Mixed.GrantShift

@[expose] public section

/-!
A trace starts no more than hist ordinary steps before its
hit. This holds for every accepted synthetic rewrite, without
assumptions on the producing high or low packet.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Mixed.PacketSpec Journal
open scoped Classical
noncomputable section
variable {α M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
    {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D}
    {w v : Journal α M D g.d}
    {i j k q r m : Nat}
    {P : Line} {p : Param} {n : Recent p}
    {x y z t a b c : Tape α M D g.d}


theorem RankTrace.capped {δ : Nat} (e : RankTrace P δ n r i j q) :
    q≤P.chart.step i p.hist := by
  obtain ⟨_,_,_,_,_,k,old,last⟩ := e
  have a : j≤P.chart.step i (k.val+1) := by rw [←old];exact P.earlier_def _ _
  have b := P.chart.order_start a (p.hist-(k.val+1))
  rw [last,←P.chart.step_add,Nat.add_sub_of_le k.isLt] at b
  exact b

namespace Evidence

theorem rebase (base : headAt v=headAt w+headAt x)
    (text : erase v=erase w++x) (cut : Canonical x) (positive : 0<headAt a) :
    Evidence F w n (x++a) b c y ↔ Evidence F v n a b c y := by

  have u : headAt w<headAt w+(headAt x+headAt a) := by omega
  have l : headAt w+headAt x<headAt w+(headAt x+headAt a) := by omega
  simp only [Evidence,cut.add,attach,erase_add,returns,text,base,head_advance,
    List.append_assoc,RankTrace,Nat.add_assoc,u,true_and,
    l]

theorem scope (e : Evidence F w n a b c y) :
    0<headAt a ∧ headAt w+headAt (a++b++c)≤
      (F.line (erase w++a++b++c++y)).chart.step (headAt w+headAt a) p.hist := by
  refine ⟨by have := e.2.2.2.2.1;omega,?_⟩
  simpa only [attach,erase_add,returns,List.append_assoc] using e.2.2.2.2.capped

theorem split (e : Evidence F w n a b c y) (eq : x++z=a++b++c)
    (reserve : (F.line (erase w++x++z++y)).chart.step (headAt w+headAt x) p.hist <
      headAt w+headAt (x++z)) : ∃ u, a=x++u ∧ z=u++b++c ∧ 0<headAt u := by
  rw [List.append_assoc (erase w),eq] at reserve
  have old := e.scope.2
  simp only [List.append_assoc] at reserve old
  have advance : headAt x<headAt a := by
    apply Nat.lt_of_not_ge
    intro bad
    exact Nat.not_le_of_lt reserve (Nat.le_trans old
      ((F.line _).chart.order_start (Nat.add_le_add_left bad _) _))

  rw [List.append_assoc a] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨u,b,c⟩|⟨u,b,c⟩
  · refine ⟨u,b,?_,by rw [b,head_advance] at advance;omega⟩
    rw [List.append_assoc];exact c
  rw [b,head_advance] at advance
  omega

end Evidence
end
end GSH.Mixed.Cold
