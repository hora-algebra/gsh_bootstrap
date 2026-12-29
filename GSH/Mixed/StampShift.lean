module

public import GSH.Mixed.Scope

@[expose] public section

/-!
Every issued rewrite through a common target has the same
symbols on the new epoch. The proof uses the genuine reserve
to the reference even on a failed history field.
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

namespace Journal

theorem finish_split (x : Tape α M D d) {t : Tape α M D d} (u : 0<headAt t) :
    finish (x++t)=plain x++finish t := by
  have ne : t≠[] := by
    rintro rfl
    exact Nat.lt_irrefl _ u
  obtain ⟨y,a,rfl⟩ := finish_end ne
  rw [←List.append_assoc,finish_add,finish_add,plain_add,List.append_assoc]

end Journal

namespace Almanac

def scope (F : Almanac T R s C L D) (k : Nat) (w : Journal α M D g.d)
    (x z y : Tape α M D g.d) :=
  x=[] ∨ (F.line (erase w++x++z++y)).chart.step (headAt w+headAt x) k <
      headAt w+headAt (x++z)

theorem rewrite_shift (text : erase v=erase w++x) (cut : Canonical x)
    (far : F.scope p.hist w x z y) (l : F.rewriteable w n (x++z) y) :
    F.rewriteable v n z y := by
  have base : headAt v=headAt w+headAt x := by
    rw [←erase_head,text,head_advance,erase_head]
  obtain ⟨a,b,c,u,e⟩ := l
  obtain ⟨f,rfl,rfl,d⟩ : ∃ f, a=x++f ∧ z=f++b++c ∧ 0<headAt f := by
    rcases far with rfl|a₀
    · exact ⟨a,rfl,u,e.scope.1⟩
    exact e.split u a₀

  exact ⟨f,b,c,rfl,(Evidence.rebase base text cut d).mp e⟩

theorem restore_shift (text : erase v=erase w++x) (cut : Canonical x)
    (far : F.scope p.hist w x z y) (after : 0<headAt z) (n : Recent p) :
    ∃ l, F.rebuild w n (x++z) y=attach w x++l ∧ F.rebuild v n z y=v++l := by
  have base : headAt v=headAt w+headAt x := by
    rw [←erase_head,text,head_advance,erase_head]
  by_cases a : F.rewriteable v n z y
  · obtain ⟨f,b,c,rfl,e⟩ := a
    have b₀ := (Evidence.rebase base text cut e.scope.1).mpr e
    refine ⟨finish f++finish b++finish c,?_,?_⟩
    · rw [←List.append_assoc,←List.append_assoc,F.rebuild_yes b₀,
        Journal.finish_split x e.scope.1]
      simp only [attach,List.append_assoc]
    rw [F.rebuild_yes e]
    simp only [List.append_assoc]
  have u := mt (rewrite_shift text cut far) a
  refine ⟨finish z,?_,F.rebuild_no a⟩
  rw [F.rebuild_no u,Journal.finish_split x after,attach,List.append_assoc]

end Almanac
end
end GSH.Mixed.Cold
