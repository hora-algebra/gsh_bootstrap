module

public import GSH.Strip.Actual

@[expose] public section

/-! The marked instruction at a real high-high contact,
and the exclusion of all such instructions off a seam. -/
set_option autoImplicit false
namespace GSH.Strip
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Dispatch Mix.Residues
variable {step m w α β u₁ u₂ : Int} {a a' c c' : S.tag}
open Mix.Tiles Survey
variable {h : H} {f : High.Line A} {z₀ u₀ s₀ : Int}
variable {X : Type} {b len cap : Nat} {J : Survey.Reading F X}
    {v : Input A M X s g}
variable {y₀ : Seed s g}
variable {give : Point s g len → H}

def Present (F : Almanac T R s C L Y) (t : Tape A M Y g.d) (i len b r : Nat)
    (step : Int) :=
  (i≤r ∧ r≤i+len ∧ r≤headAt t ∧ MarkedAt T R t i r) ∨
  (Geom.Unmarked (Tape.observed T R t) i (i+len+1) ∧
    ∃ q, 0<q ∧ q≤g.d ∧ Distant F t i b q r step)

theorem missing (wide : len≤n) (localRoom : i+len≤headAt t)
    (no : ∀ r, ¬Present F t i len b r step) (give : Point s g len → H) :
    priority S len b step w give (J.input n cap m t i)=none := by
  by_cases first : ∃ z : Fin (len+1), Near (J.input n cap m t i) z
  · obtain ⟨z,d⟩ := first
    exact (no (i+z.val) (.inl ⟨by omega,by omega,by omega,(near_iff wide).mp d⟩)).elim
  apply quiet give (not_exists.mp first)
  intro y α β v
  obtain ⟨r,d,e,_,_⟩ := far_true v
  apply no r
  refine Or.inr ⟨?_,_,Nat.succ_pos y.2.val,y.2.isLt,d⟩

  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro a b
    apply Classical.byContradiction
    intro marked
    apply first
    refine ⟨⟨l-i,by omega⟩,(near_iff wide).mpr ?_⟩
    change MarkedAt T R t i (i+(l-i))
    rw [Nat.add_sub_of_le a]
    exact ⟨marked,fun j x y => ih j y x (by omega)⟩

theorem present (wide : len≤n) (large : step≤2*(cap:Int)) (early : b≤s.R)
    (d : Present F t i len b r step) (div : step∣m) :
    ∃ v α, locate len b step (J.input n cap m t i)=some (v,α,F.seam t r) ∧
    α%step=((r:Int)-i)%step ∧ path (T:=T) (R:=R) t i (route v)=r := by
  rcases d with ⟨a,b,c,d⟩|⟨pre,q,pos,small,d⟩
  · exact near_yes wide a b c d
  · exact far_yes wide pre large early pos small d div

end
end GSH.Strip
