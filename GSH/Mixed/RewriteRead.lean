module

public import GSH.Mixed.Revised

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
namespace Almanac
variable (F : Almanac T R s C L D) (w : Journal α M D g.d) (h : Recent p)
    (A : Capsule (Symbol (α×Bool) M D g.d))

theorem rebuild_write :
    Quad (fun a b c (_ : Tape α M D g.d) => A.read (w++finish a++finish b++finish c)) := by
  obtain ⟨B,r⟩ := Journal.tagged A.capture
  refine ⟨B,?_⟩
  intro a b c d x y z v e f k _
  have u := r e
  have v := r f
  have t := r k
  simp only [Capsule.capture_read] at u v t
  simp only [Capsule.read,Capsule.act_append,u,v,t]

theorem rewriteable_read : Bilateral (F.rewriteable w h) := by
  apply (Evidence.regular F w h).left.project.by_equal
  intro x y a b k
  have e (u v : Tape α M D g.d) :
      (∃ a b, u=a++b ∧ ∃ c d, a=c++d ∧ Evidence F w h c d b v) ↔
      F.rewriteable w h u v := by
    constructor
    · rintro ⟨_,b,rfl,c,d,rfl,e⟩
      exact ⟨c,d,b,rfl,e⟩
    rintro ⟨a,b,c,rfl,e⟩
    exact ⟨_,c,rfl,a,b,rfl,e⟩
  exact (propext (e x y)).symm.trans (k.trans (propext (e a b)))

theorem rebuild_mark : Bilateral (fun x y z => A.read (F.rebuild w h x y)=z) := by
  apply Bilateral.families A.small
  intro z
  have yes := ((Evidence.regular F w h).two (rebuild_write w A)
    (fun e a => e ∧ a=z)).left.project
  have no := (rewriteable_read F w h).two (Bilateral.left (Journal.tagged A))
    (fun e a => ¬e ∧ A.act w a=z)
  apply (yes.two no Or).by_equal
  have e (u v : Tape α M D g.d) :
      ((∃ a b, u=a++b ∧ ∃ c d, a=c++d ∧ Evidence F w h c d b v ∧
        A.read (w++finish c++finish d++finish b)=z) ∨
        ¬F.rewriteable w h u v ∧ A.act w (A.read (finish u))=z) ↔
      A.read (F.rebuild w h u v)=z := by
    constructor
    · rintro (⟨_,b,rfl,c,d,rfl,e,t⟩|⟨a,b⟩)
      · rwa [rebuild_yes e]
      rwa [rebuild_no a,A.read_append]
    intro l
    by_cases k : F.rewriteable w h u v
    · obtain ⟨a,b,c,rfl,m⟩ := k
      rw [rebuild_yes m] at l
      exact Or.inl ⟨_,c,rfl,a,b,rfl,m,l⟩
    rw [rebuild_no k,A.read_append] at l
    exact Or.inr ⟨k,l⟩
  exact fun x y a b k => (propext (e x y)).symm.trans (k.trans (propext (e a b)))

theorem rebuild_read : Bilateral (fun x y => A.read (F.rebuild w h x y)) := by
  apply (rebuild_mark F w h A).by_equal
  intro a b c d k
  exact (iff_of_eq (congrFun k _)).mpr rfl

end Almanac
end
end GSH.Mixed.Cold

