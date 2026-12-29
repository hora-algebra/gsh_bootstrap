module

public import GSH.Pinning.Protection

@[expose] public section

/-!
Consequences for the intended family selected before actual
tags. For a fixed guard and remainder all ordinary late
displacements have the same strong phase. The nominal portion
of every unshifted extra can be assigned an exact joint phase.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse Mix.Residues
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k) {t : B.F.Tag} {x : Int}

theorem phase_div {q : Int} {j : High.Family n}
    (qp : 0<q) (qh : q<(B.F.lev (j.h.val+1)).d) :
    q*P.σ∣(B.F.lev (j.h.val+1)).T :=
  (B.G.B.R.a.step j.h.val).phase q qp qh

theorem strong_phase {q : Int} {j : High.Family n}
    (l : B.F.L t x) (e : (B.F.info t).1=.ordinary j) (late : j.late=true)
    (qp : 0<q) (qh : q<(B.F.lev (j.h.val+1)).d) :
    x%(q*P.σ)=B.F.offset t%(q*P.σ) := by
  rw [←Int.emod_emod_of_dvd x (B.phase_div qp qh),B.low_phase l e late]

theorem divisibility (j : Nat) : P.Φ∣(B.F.lev j).L := by
  have low : P.Φ∣B.Q := Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)
  exact Int.dvd_trans low (Int.dvd_trans (Int.dvd_mul_left ..)
    (Int.dvd_trans B.G.B.R.lead (B.G.B.R.front j)))

theorem extra_phase (l : B.F.L t x) (h : ∀ j, (B.F.info t).1≠.ordinary j)
    {v : Int} (yes : B.Aphase t.1=v%P.D) (mode : B.pre t.1=(v/P.D)%P.Φ) :
    x%P.Φ=v%P.Φ := by
  obtain ⟨_,_,_,_,e⟩ := B.extra_before l h
  rw [e,yes]
  have eq : B.pre t.1%P.Φ=(v/P.D)%P.Φ := by rw [mode,Int.emod_emod]
  rw [congr_add (show (v%P.D)%P.Φ=(v%P.D)%P.Φ from rfl)
      (congr_mul (show P.D%P.Φ=P.D%P.Φ from rfl) eq),
    Int.emod_add_mul_ediv]

theorem high_order : P.Φ∣B.W.P.A.W.N := by
  have e : P.Φ∣B.Q := Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)
  exact Int.dvd_trans e (Int.dvd_trans (B.W.P.A.div (inner n))
    (Int.dvd_trans (Int.dvd_mul_right ..) (B.W.P.A.W.divides _)))

theorem lower_bound : P.pad<B.F.a := by
  let p := B.G.B.R
  have e : p.a.w 0=p.D*p.Q*p.first*P.pad := rfl
  have d : P.pad∣p.a.w 0 := by rw [e];exact Int.dvd_mul_left ..
  have := Int.le_of_dvd (p.a.pos 0) d
  have := P.pp
  change P.pad<2*p.a.w 0+2
  omega

theorem period_bound (i : Nat) :
    10000*P.pad<(B.F.lev (i+1)).d := by
  have p := B.lower_bound
  have m : 0≤(B.F.lev i).M := (B.G.B.R.a.positive i).1
  have d : 1000*((B.F.lev (i+1)).rho+1)<(B.F.lev (i+1)).d :=
    (B.G.B.R.a.step i).d
  have rho : 100*((B.F.lev i).M+B.F.a+10)<(B.F.lev (i+1)).rho :=
    (B.G.B.R.a.step i).rho
  have := P.pp
  omega

theorem right_to_left {a b : Int} (l : B.F.L t a) (r : B.F.R t b) :
    0≤a+b ∧ a+b<B.F.N := by
  have d := B.F.agree l r
  exact ⟨d.1,d.2.1⟩

end GSH.Pinning.Assembly

