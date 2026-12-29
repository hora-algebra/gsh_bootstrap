module

public import GSH.Multiple.Local

@[expose] public section

/-!
Short lists of ordered pairs at two resolutions. The right arm
needs one hypothetical agreeing left to verify these values. The
verification is insensitive to the choice of such an arm.
-/
set_option autoImplicit false
namespace GSH.Multiple
open Pack Stages
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}

abbrev Pair (E : Fin s → Type) (k : Nat) := Alphabet E k × Alphabet E k
abbrev Lists (E : Fin s → Type) (k : Nat) := Bool → Pair E k → Prop

namespace Built
variable (a : Built E D δ k c)

def mixed (z : Words a.p) (w : Bool) (p : Pair E k) :=
  p.1≠p.2 ∧ ∃ x y, a.h.cyc.left p.1 x ∧ a.h.cyc.right p.2 y ∧
    Close a.h.cyc.m (s*radius δ w) (x+y) (a.tower.total z)

def equal (z : Words a.p) (w : Bool) (i : Fin s) (p : Pair E k) :=
  ∃ x, (a.stage i).trace w (block z i) x ∧ (⟨i,x⟩,⟨i,x⟩)=p

def lists (z : Words a.p) : Lists E k :=
  fun w p => a.mixed z w p ∨ ∃ i, a.equal z w i p

theorem short (z : Words a.p) (w : Bool) :
    Mix.Small (a.lists z w) (1+4*s) := by
  have common : Mix.Small (a.mixed z w) 1 := by
    have report (p : Pair E k) (hit : a.mixed z w p) :
        Cyclic.reported a.h.cyc (a.tower.total z) p := by
      obtain ⟨n,x,y,l,r,t⟩ := hit
      exact ⟨n,x,y,l,r,loosen (Int.mul_le_mul_of_nonneg_left
        (smaller (Int.le_of_lt a.h.pos) w) (Int.natCast_nonneg _)) t⟩
    exact Mix.Small.unique fun p q h g => Cyclic.reported.unique (report p h) (report q g)
  have self (i : Fin s) : Mix.Small (a.equal z w i) 4 :=
    ((a.stage i).bound w (block z i)).image (fun x => (Sigma.mk i x,Sigma.mk i x))
  have all := Mix.Small.overList (r:=a.equal z w) (List.finRange s) (fun i _ => self i)
  rw [List.length_finRange,Nat.mul_comm] at all
  exact (common.or all).implies (fun _ h => h.imp_right fun ⟨i,h⟩ => ⟨i,Count.fin_mem i,h⟩)

variable {a} {x x' y z : Words a.p} {p : Pair E k} {t u : Tag a.p}

theorem sum_near (e : ∀ j, Close ((base a.p).B j) (narrow δ) (x j) (z j)) :
    Close a.h.cyc.m (s*narrow δ) (a.tower.total x) (a.tower.total z) := by
  have hit (i : Fin s) :
      Close a.h.cyc.m (narrow δ) (a.tower.common x i) (a.tower.common z i) := by
    rw [←(a.stage i).common_B]
    exact e ⟨i,_⟩
  have close := sum_close hit (List.finRange s)
  rw [List.length_finRange] at close
  exact close

theorem nested (e : ∀ j, Close ((base a.p).B j) (narrow δ) (x j) (z j)) :
    a.lists x false p → a.lists z true p := by
  rintro (⟨ne,l,r,ok,o,h⟩|⟨i,q,sh,pq⟩)
  · have t : (s:Int)*narrow δ+s*narrow δ≤s*δ := by
      rw [←Int.mul_add]
      exact Int.mul_le_mul_of_nonneg_left (double (Int.le_of_lt a.h.pos)) (Int.natCast_nonneg _)
    exact Or.inl ⟨ne,l,r,ok,o,loosen t (h.trans (sum_near (a:=a) e))⟩
  · exact Or.inr ⟨i,q,(a.stage i).nested (fun j => e ⟨i,j⟩) sh,pq⟩

theorem caught (neq : t≠u) (l : a.tower.L t x) (r : a.tower.R u y)
    (e : ∀ j, Close ((base a.p).B j) (narrow δ) (x j+y j) (z j)) :
    a.lists z false (a.tower.label t,a.tower.label u) := by
  by_cases diff : a.tower.label t≠a.tower.label u
  · have hit := sum_near (a:=a) (x:=valSum x y) (z:=z) e
    erw [Tower.total_add,Tower.total_left l] at hit
    exact Or.inl ⟨diff,_,_,l.2.1,r.2.1,hit⟩
  have hs : a.tower.label t=a.tower.label u := Classical.byContradiction diff
  right
  rw [hs]
  obtain ⟨i,v⟩ := t
  obtain ⟨j,w⟩ := u
  have eq : i=j := Sigma.mk.inj hs |>.1
  subst j
  have ne : v≠w := fun t => neq (congrArg (Sigma.mk i) t)
  exact ⟨i,_,(a.stage i).covered ne l.1 r.1 (fun j => e ⟨i,j⟩),rfl⟩

theorem invariant (l : a.tower.L t x) (l' : a.tower.L t x') (r : a.tower.R t y) :
    a.lists (valSum x y)=a.lists (valSum x' y) := by
  have ht : a.tower.total (valSum x y)=a.tower.total (valSum x' y) := by
    erw [Tower.total_add,Tower.total_add,Tower.total_left l,Tower.total_left l']
  have mixedEq (w : Bool) (p : Pair E k) :
      a.mixed (valSum x y) w p=a.mixed (valSum x' y) w p := by
    unfold mixed
    erw [ht] <;> rfl
  funext w p
  unfold lists
  rw [mixedEq]
  have selfEq (i : Fin s) :
      a.equal (valSum x y) w i=a.equal (valSum x' y) w i := by
    have equalTrace : (a.stage i).trace w (block (valSum x y) i)=
        (a.stage i).trace w (block (valSum x' y) i) := by
      by_cases b : i=t.1
      · subst i
        exact (a.stage t.1).same l.1 l'.1 r.1 w
      · erw [Tower.passive l y b,Tower.passive l' y b]
    funext q
    unfold equal; rw [equalTrace]
  simp only [selfEq]

end Built
end GSH.Multiple
