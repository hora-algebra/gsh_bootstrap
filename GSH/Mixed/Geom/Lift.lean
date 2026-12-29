module

public import GSH.Mixed.Geom.CleanRun
public import GSH.Mixed.Geom.Steps

@[expose] public section

/-! Restoring arbitrary chains of deleted turns within a small
clean interval. The start of the restored segment may be the
input of a zero-width panel. -/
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
variable {a b n q : Nat} {f : Line α} {B : Panel K w T t}
  {y : Run α → Prior → D}

theorem Panel.unshift (B : Panel K w T t) (e : B.phase=f) :
    shift f ((B.start:Int)-B.edge) = B.run.f := by
  rw [←e]
  funext i
  unfold Panel.phase shift
  congr 1
  omega

theorem Panel.restore (B : Panel K w T t) (e : B.phase=f) :
    shift f ((B.start:Int)-B.first) = B.run.f := by
  rw [←e]
  funext i
  unfold Panel.phase shift
  have size := B.advance
  have t := B.ok.run.support.primitive.2.1.natural i B.erased
  rw [show (B.edge:Int)=(B.first:Int)+(B.erased:Int)*B.run.q by
    rw [size,Int.natCast_add,Int.natCast_mul]]
  rw [show (B.first:Int)+(B.erased:Int)*B.run.q-B.start+
    ((B.start:Int)-B.first+i)=i+(B.erased:Int)*B.run.q by omega]
  exact t

theorem Panel.deleted_letters (B : Panel K w T t) :
    Same B.first B.edge (line R.letter w) B.run.f := by
  have lo := Nat.le_trans B.ok.run.offset.1 B.aligned.1.bounds.1
  have hi := Nat.le_trans B.aligned.2.1.bounds.2 B.ok.inner.1
  exact fun i a b => B.ok.run.support.letters i (by omega) (by omega)

namespace CleanRun
variable (h : CleanRun T R t a b q f) (small : q≤K.Q₀)
  (text : t=K.project w T y)
include h small text

theorem extend {x : Nat} (before : a≤K.coord w x) (later : K.coord w x≤n)
    (margin : n+3*g.d≤b) (free : FreeGap K w T y t x) (bound : x≤w.length) :
    ∃ j, x≤j ∧ j≤w.length ∧ K.coord w j=n ∧
      Same x j (line R.letter w) (shift f ((K.coord w x:Int)-x)) := by
  by_cases equal : K.coord w x=n
  · exact ⟨x,Nat.le_refl _,bound,equal,fun _ _ _ => by omega⟩
  have live : x<w.length := by
    have := Control.coord_last text
    have := h.inside (by omega)
    by_cases e : x=w.length
    · rw [e] at later equal
      omega
    omega
  rcases free.advance text live with read|⟨B,k,eq,large⟩
  · have step := read.1
    obtain ⟨j,l,r,next,same⟩ := extend (x:=x+1) (by omega) (by omega)
      margin (read.clear T y) live
    refine ⟨j,by omega,r,next,?_⟩
    rw [show (K.coord w (x+1):Int)-((x+1:Nat):Int)=(K.coord w x:Int)-x by omega] at same
    intro i lo hi
    by_cases first : i=(x:Int)
    · rw [first,←read.2,h.label before (by omega)]
      unfold shift
      congr 1
      omega
    exact same _ (by omega) hi
  · have pos : 0<B.erased := by
      have := B.advance
      by_cases e : B.erased=0
      · rw [e,Nat.zero_mul] at this
        omega
      omega
    have p := k.coords
    rw [eq] at p
    have phase := (h.deleted (B:=B) small pos (by omega) (by omega)).2
    have rb : B.edge≤w.length := Nat.le_trans B.ok.early.2.2.1 B.ok.within
    obtain ⟨j,l,r,next,same⟩ := extend (x:=B.edge) (by omega) (by omega)
      margin k.clear.2 rb
    rw [p.2.1,B.unshift phase] at same
    refine ⟨j,by omega,r,next,?_⟩
    rw [p.1,←eq,B.restore phase]
    intro i lo hi
    by_cases prior : i<(B.edge:Int)
    · exact B.deleted_letters _ lo prior
    exact same _ (by omega) hi
termination_by w.length-x

theorem restore_span (lo : a≤i) (hi : j+3*g.d≤b) (le : i≤j) :
    ∃ x z, x≤z ∧ z≤w.length ∧ K.coord w x=i ∧ K.coord w z=j ∧
      x+(j-i)≤z ∧ Same x z (line R.letter w) (shift f ((i:Int)-x)) := by
  have := h.inside (by have := g.positive;omega)
  obtain ⟨x,free,live,eq⟩ := FreeGap.find text (show i≤headAt t by omega)
  obtain ⟨z,order,bound,late,same⟩ := h.extend small text (by omega) (by omega) hi free live
  have := K.coord_mono w order
  rw [eq] at same
  exact ⟨x,z,order,bound,eq,late,by omega,same⟩

end CleanRun
end
end GSH.Mixed.Geom
