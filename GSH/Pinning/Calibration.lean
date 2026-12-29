module

public import GSH.Pinning.Passive

@[expose] public section

/-!
The fixed fine phase and calibrated least guard digit supply
a common phase of the complete scalar on inner arms. The two
later extra modules fix every guard digit. This determines
the actual nominal displacement modulo the final trial level.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k)

theorem below_initial : P.D*B.Q<B.F.a := by
  have u : P.D*B.Q ≤ B.G.B.R.a.w 0 := B.G.B.R.scale
  have v := B.G.B.R.a.pos 0
  change P.D*B.Q<2*B.G.B.R.a.w 0+2
  omega

theorem below_L (j : Nat) : P.D*B.Q<(B.F.lev j).L := by
  have a := B.below_initial
  have s := B.F.init.2.2.2
  have p := B.F.ap
  have u : (B.F.lev 0).L≤(B.F.lev j).L :=
    Int.le_of_dvd (B.G.B.R.a.LP j) (B.G.B.R.a.through (Nat.zero_le _))
  omega

theorem small_rem {t : B.F.Tag} {x : Int}
    (h : ∀ j, (B.F.info t).1≠.ordinary j) (l : B.F.L t x) :
    x%(B.F.lev n).L<B.F.a := by
  obtain ⟨g,_,d,r,_⟩ := B.extra_before l h
  rw [r,Int.emod_eq_of_lt d.1 (Int.lt_trans d.2 (B.below_L _))]
  exact Int.lt_trans d.2 B.below_initial

theorem fixed_rem {t : B.F.Tag} {x : Int}
    (h : (B.F.info t).1=.outer ∨ (B.F.info t).1=.positive) (l : B.F.L t x) :
    x%(B.F.lev n).L=B.Aphase t.1+P.D*B.fixed t.1 := by
  have o : ∀ j, (B.F.info t).1≠.ordinary j := by
    intro j
    rcases h with e|e <;> rw [e] <;> simp
  obtain ⟨g,u,d,r,_⟩ := B.extra_before l o
  have no : t.1.1≠inner n := by
    intro e
    have q : (B.F.info t).1=.inner := by
      change role t.1.1 (B.G.hint t.1)=_
      rw [e]
      rfl
    rcases h with eq|eq <;> rw [eq] at q <;> contradiction
  rw [r,Int.emod_eq_of_lt d.1 (Int.lt_trans d.2 (B.below_L _)),B.locked u no]

theorem extra : ExtraCaps B.F P.Q₀ where
  inner := by
    intro t x x' l l' h q a b
    have o : ∀ j, (B.F.info t).1≠.ordinary j := by simp [h]
    obtain ⟨_,_,_,_,r⟩ := B.extra_before l o
    obtain ⟨_,_,_,_,r'⟩ := B.extra_before l' o
    rw [←Int.emod_emod_of_dvd x (P.phases q a b),
      ←Int.emod_emod_of_dvd x' (P.phases q a b),r,r']
  exact := fun l l' h => (B.fixed_rem h l).trans (B.fixed_rem h l').symm

theorem low_phase {t : B.F.Tag} {x : Int} (l : B.F.L t x) {j : High.Family n}
    (e : (B.F.info t).1=.ordinary j) (late : j.late=true) :
    x%(B.F.lev (j.h.val+1)).T=B.F.offset t := by
  obtain ⟨a,lo,_,d,_⟩ := (B.F.left l).2.2 j e
  unfold High.Frame.band at d
  rw [ite_eq_left late] at d
  have small : B.F.offset t<B.F.a := by
    obtain ⟨w,rfl,rfl,u⟩ := l
    have ne : w.t.1≠inner n := by
      intro eq
      change role w.t.1 (B.G.hint w.t)=_ at e
      rw [eq] at e
      contradiction
    have tag : B.typeOf w.t=.ordinary j := e
    have z : B.isLate w.t := by
      rintro f hf
      rw [tag] at hf
      cases hf
      exact late
    obtain ⟨p,r,v⟩ := B.passive (x:=w) u.2.1 z
    have lph := B.phase u.1.1 u.2.1 z
    rw [Aphase,v] at lph
    change B.offset w.t<B.F.a
    rw [offset,tag,v]
    simp only [late,ite_true]
    have hit := (B.offset_range u.1.1).2
    rw [lph,B.locked u.1.1.1.1 ne] at hit
    exact Int.lt_trans hit B.below_initial
  have m : B.F.a<(B.F.lev (j.h.val+1)).T := B.G.B.R.a.initial_lt _
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d.2.2)
  exact eq.trans (Int.emod_eq_of_lt lo (Int.lt_trans small m))

end GSH.Pinning.Assembly

