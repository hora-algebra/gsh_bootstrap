module

public import GSH.Tether.Palette

@[expose] public section

/-!
A finite family of restart histories can be made rigid
under prefix-state equivalence without changing any of
the specified chronological questions or answers.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cinder

variable {A I U V : Type} {q : Inquiry A U V}

def Rigid (r : q.Reader) (set : I → List A) :=
  ∀ i x, r.C.act x=r.C.act (set i) → x=set i

theorem isolate (ok : q.Tests) (finite : Listed I) (set : I → List A) :
    ∃ r : q.Reader, Rigid r set := by
  obtain ⟨r⟩ := ok.realize
  have all : Observable (fun x i => x=set i) :=
    Observable.families finite (fun i => Observable.exact_word (set i))
  obtain ⟨D,h⟩ := all
  let s : q.Reader :=
    ⟨r.C.pair D,fun _ _ e => r.earlier (congrArg Prod.fst
       ((Capsule.pair_read _ _ _).symm.trans (e.trans (Capsule.pair_read _ _ _)))),
     fun _ _ _ _ e f => r.answer
       (congrArg Prod.fst
         ((Capsule.pair_read _ _ _).symm.trans (e.trans (Capsule.pair_read _ _ _))))
       (congrArg Prod.fst
         ((Capsule.pair_read _ _ _).symm.trans (f.trans (Capsule.pair_read _ _ _))))⟩
  refine ⟨s,?_⟩
  intro i x e
  have a : (r.C.pair D).read x=(r.C.pair D).read (set i) := congrFun e s.C.nil
  rw [Capsule.pair_read,Capsule.pair_read] at a
  exact Eq.mpr (congrFun (h (congrArg Prod.snd a)) i) rfl

end Cinder
end
end GSH.Fixture

