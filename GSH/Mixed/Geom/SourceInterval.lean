module

public import GSH.Mixed.Geom.Offsets
public import GSH.Mixed.Geom.Seam

@[expose] public section

/-! A structural terminal interval inside a protected physical
right strip has a single actual support also at large periods. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


open Tape
variable {a b n n₂ k q : Nat} {f : Line α} {y : Run α → Prior → D}

namespace Straight
variable (h : Straight K w n n₂) (text : t=K.project w T y)
include h

theorem step (lo : n≤x) (hi : x<n₂) :
    K.coord w (x+1)=K.coord w x+1 := by
  have := h.fix x lo (by omega)
  have := h.fix (x+1) (by omega) hi
  omega

include text

theorem read (lo : n≤x) (hi : x<n₂) : K.Read w t x := by
  have := h.live
  have advance := h.step lo hi
  rcases Control.progress text (show x<w.length by omega) with e|⟨B,k,l,r⟩
  · exact e
  have := k.gap l (Nat.le_of_lt r)
  have := k.gap (x:=x+1) (by omega) r
  omega

theorem raw (clean : CleanRun T R t a b q f) (lo : K.coord w n≤a)
    (hi : b≤K.coord w n₂) (room : a<b) :
    ∃ i j, n≤i ∧ j≤n₂ ∧ K.coord w i=a ∧ K.coord w j=b ∧
      j+a=i+b ∧ Same i j (line R.letter w) (shift f ((a:Int)-i)) := by
  have inOrder : n≤n₂ := by
    by_cases e : n₂≤n
    · have := K.coord_mono w e
      omega
    omega
  have := h.fix n₂ inOrder (Nat.le_refl _)
  let i := n+(a-K.coord w n)
  let j := n+(b-K.coord w n)
  have li : n≤i := by unfold i;omega
  have rj : j≤n₂ := by unfold j;omega
  have gap : j+a=i+b := by unfold i j;omega
  have left := h.fix i li (by omega)
  have right := h.fix j (by omega) rj
  have eq : K.coord w i=a := by unfold i at *;omega
  refine ⟨i,j,li,rj,eq,by omega,gap,?_⟩
  intro z l r
  have e := h.fix z.toNat (by omega) (by omega)
  have rd := h.read text (x:=z.toNat) (by omega) (by omega)
  rw [show z=(z.toNat:Int) by omega,←rd.2,clean.label (by omega) (by omega)]
  unfold shift
  congr 1
  omega

theorem enclose (clean : CleanRun T R t a b q f) (lo : K.coord w n≤a)
    (hi : b≤K.coord w n₂) (room : a+4*K.pre≤b) :
    ∃ B : Panel K w T t, B.Actual y ∧ B.Covers a b q f := by
  have := g.positive
  have := K.wide
  have := h.live
  obtain ⟨i,j,_,_,li,rj,gap,same⟩ := h.raw text clean lo hi (by omega)
  obtain ⟨F,l,r,_,_,ok⟩ := Run.large_interval (L:=2*K.pre) (by omega)
    (by omega) clean.small (shifted_least clean.least _) same
  obtain ⟨B,k,rfl⟩ := Panel.at_run text ok
  have := k.enclose l r
  have := clean.small
  have := B.ok.run.small
  obtain ⟨period,phase⟩ := clean.sees (B:=B) (by omega)
  exact ⟨B,k,period,phase,by omega,by omega⟩

end Straight

theorem HighMeeting.criterion (h : HighMeeting K w n i j n₂)
    (text : A.text=K.project w T y) (site : A.line.site x) (live : x<A.stop)
    (probe : FirstBreak T R A.text (A.ruler.scalar x+k) b q f)
    (lo : K.coord w j≤A.ruler.scalar x+k) (hi : b≤K.coord w n₂)
    (room : A.ruler.scalar x+k+4*K.pre≤b) :
    ∃ B : Panel K w T A.text, B.Actual y ∧ Criterion B s (A.ruler.scalar x) k b q f := by
  have := g.positive
  have := K.wide
  obtain ⟨B,z,c⟩ := h.straight.enclose text probe.toCleanRun lo hi room
  exact ⟨_,z,Criterion.make site live probe (by omega) c⟩

end
end GSH.Mixed.Geom
