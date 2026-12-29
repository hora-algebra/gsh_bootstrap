module

public import GSH.Pinning.Arithmetic

@[expose] public section

/-!
The numerical domain of an entire intended extra sweep. These
conditions are chosen independently of the row data and of the
eventual concrete tag. In the inner domain the small residue
can vary but has a common phase. For the two other domains this
residue is fixed.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse Mix.Residues
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    {D : B.Draft z r j b u} {t : B.F.Tag} {x y α : Int}

def Extra (r : Role n) := ∀ i, r≠.ordinary i

theorem later {r : Role n} (h : Extra r) (e : r≠.inner) : r=.outer ∨ r=.positive := by
  cases r with
  | ordinary j => exact (h j rfl).elim
  | inner => contradiction
  | _ => simp

namespace Draft
variable (D : B.Draft z r j b u)

structure Region (α x : Int) : Prop where
  large : 10000*((B.F.lev n).M+B.F.a)<x
  short : 1000*x<B.F.N
  low : x%(B.F.lev n).L<B.F.a
  phase : x%P.Φ=(α+P.D*u)%P.Φ
  pin : r≠.inner → x%(B.F.lev n).L=α+P.D*D.value

variable {D}
theorem Region.guardPhase {q : Int} (h : D.Region α x)
    (p : 0<q) (s : q≤P.Q₀) :
    q∣x%(B.F.lev n).L-(α+P.D*u) := by
  have d := Int.dvd_trans (Int.dvd_mul_right ..) (P.phases q p s)
  have c := Int.dvd_trans d (B.divisibility n)
  apply Int.dvd_of_emod_eq_zero
  rw [←Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod_of_dvd _ c]
  exact down h.phase d

theorem Region.intended {v : Int} {D : B.Draft z r j b (v/P.D)}
    (h : D.Region (v%P.D) x) : x%P.Φ=v%P.Φ := by
  rw [h.phase,Int.emod_add_mul_ediv]

end Draft

namespace Request
variable {R : Request D} {i : Fin P.copies}

theorem Issued.region (g : R.Issued i t x y)
    (ex : Extra r) (a : B.Aphase t.1=α) : D.Region α x := by
  have l := g.1.2.2.1
  have role : (B.F.info t).1=r := congrArg Prod.fst g.1.1
  have out : ∀ j, (B.F.info t).1≠.ordinary j := by rw [role];exact ex
  obtain ⟨_,_,_,_,cg⟩ := B.extra_before l out
  refine ⟨B.extraLong l out,(B.leftShort l).2,B.small_rem out l,?_,?_⟩
  · rw [cg,a,g.2.2.2.2.2.2.2.1,Int.add_emod α,Int.add_emod α (P.D*u),
      Int.mul_emod P.D (u%P.Φ),Int.emod_emod,←Int.mul_emod]
  · intro ne
    have hp := later ex ne
    rw [B.fixed_rem (by rw [role];exact hp) l,a,g.2.2.2.2.1 ne]

theorem Issued.late (g : R.Issued i t x y) {q : Int} {f : High.Family n}
    (e : r=.ordinary f) (late : f.late=true)
    (p : 0<q) (s : q<(B.F.lev (f.h.val+1)).d) :
    x%(q*P.σ)=B.F.offset t%(q*P.σ) :=
  B.strong_phase g.1.2.2.1 ((congrArg Prod.fst g.1.1).trans e) late p s

theorem Issued.injective (g : R.Issued i t x y)
    {i' : Fin P.copies} {t' : B.F.Tag} {x' y' : Int} (g' : R.Issued i' t' x' y')
    (e : x=x') : i=i' := by
  subst x'
  have h := B.westUnique g.1.2.2.1 ⟨g'.1.2.2.1,y',g'.1.2.2.2.1⟩
  exact R.issue_distinct g g' (congrArg Prod.fst h)

end Request
end GSH.Pinning.Assembly

