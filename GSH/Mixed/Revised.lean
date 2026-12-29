module

public import GSH.Mixed.Evidence

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m n δ : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {p : Param} {P Q : Line} {a : Rank p}
    {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}

open Journal
variable {h : Recent p} {a b c x y z : Tape α M D g.d}

namespace Almanac

def rewriteable (F : Almanac T R s C L D) (w : Journal α M D g.d) (h : Recent p)
    (x y : Tape α M D g.d) :=
  ∃ a b c, x=a++b++c ∧ Evidence F w h a b c y

def rebuild (F : Almanac T R s C L D) (w : Journal α M D g.d) (h : Recent p)
    (x y : Tape α M D g.d) :=
  if k : F.rewriteable w h x y then
    w++finish k.choose++finish k.choose_spec.choose++finish k.choose_spec.choose_spec.choose
  else w++finish x

theorem rebuild_yes (k : Evidence F w h a b c y) :
    F.rebuild w h (a++b++c) y=w++finish a++finish b++finish c := by
  have r : F.rewriteable w h (a++b++c) y := ⟨a,b,c,rfl,k⟩
  rw [rebuild,dite_eq_left r]
  obtain ⟨e,u⟩ := r.choose_spec.choose_spec.choose_spec
  obtain ⟨m,n,l⟩ := k.unique u e
  rw [←l,←n,←m]

theorem rebuild_no (k : ¬F.rewriteable w h x y) :
    F.rebuild w h x y=w++finish x := dite_eq_right k

theorem erase_rebuild (F : Almanac T R s C L D) (w : Journal α M D g.d)
    (h : Recent p) (x y : Tape α M D g.d) :
    erase (F.rebuild w h x y)=erase w++x := by
  by_cases k : F.rewriteable w h x y
  · obtain ⟨a,b,c,rfl,e⟩ := k
    rw [rebuild_yes e]
    simp only [erase_add,erase_finish,List.append_assoc]
  rw [rebuild_no k,erase_add,erase_finish]

theorem rebuild_fixed (k : CommonSite F (headAt w) (attach w (x++y)) (attach w (x++z))
      (headAt w+headAt x)) (h : Recent p) :
    F.rebuild w h x y=F.rebuild w h x z := by
  by_cases e : F.rewriteable w h x y
  · obtain ⟨a,b,c,rfl,e⟩ := e
    rw [rebuild_yes e,rebuild_yes (e.transfer k)]
  have v : ¬F.rewriteable w h x z := by
    rintro ⟨a,b,c,rfl,u⟩
    exact e ⟨_,_,_,rfl,u.transfer k.symm⟩
  rw [rebuild_no e,rebuild_no v]

end Almanac
end
end GSH.Mixed.Cold

