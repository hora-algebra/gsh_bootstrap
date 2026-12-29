module

public import GSH.Avoider.Window

@[expose] public section

/-!
Literal observations at a receiving cut. The anchor z is an
actual visible site between 2L and 3L in synthetic coordinates.
It is used only to prove independence of all farther context.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w : Word α} {c p q θ z : Nat} {s : Signal M V}

namespace Reader
theorem windowSite (cut : d.H≤c) (room : c+1000*d.L≤w.length)
    (lo : d.H+d.R≤p) (hi : p≤3*d.L) :
    (D.synthetic T d (window d (w.drop c)) θ s).site p ↔
      (D.line T d w).site (p+(c-d.H)) := by
  have := d.localData
  rw [visible lo]
  unfold window
  rw [lineTake (by omega) (by rw [List.length_drop]; omega),
    lineDrop _ (by omega) (by omega),show p-d.H+c=p+(c-d.H) by omega]

theorem windowData (cut : d.H≤c) (lo : d.H+d.R≤p) (hi : p≤3*d.L) :
    (D.synthetic T d (window d (w.drop c)) θ s).theta p+(c-d.H)=
      (D.line T d w).theta (p+(c-d.H)) ∧
    (D.synthetic T d (window d (w.drop c)) θ s).signal p=
      (D.line T d w).signal (p+(c-d.H)) := by
  have := d.localData
  rw [(sees lo).1,(sees lo).2]
  have read := D.dataTake (w.drop c) (show p-d.H+3*d.gap≤1000*d.L by omega)
  unfold window
  rw [read.1,read.2,show p+(c-d.H)=p-d.H+c by omega]
  exact ⟨by change _=D.theta d w _; have := D.thetaDrop d w c (p-d.H); omega,
    D.sigDrop d w c (p-d.H)⟩

theorem windowProduct (cut : d.H≤c) (lo : d.H≤p) (order : p≤q) (hi : q≤3*d.L) :
    (D.synthetic T d (window d (w.drop c)) θ s).product p q=
      (D.line T d w).product (p+(c-d.H)) (q+(c-d.H)) := by
  change T.prod (part ((w.drop c).take (1000*d.L)) (p-d.H) (q-d.H))=
    T.prod (part w _ _)
  rw [part.take _ (by omega),part.shift,
    show p-d.H+c=p+(c-d.H) by omega,show q-d.H+c=q+(c-d.H) by omega]
end Reader

namespace Inputs
variable (inp : Inputs A T d D)
include inp

theorem observe (her : Hereditary A) (hw : A w) (cut : d.H≤c)
    (room : c+1000*d.L≤w.length) (time : θ≤2*d.H) (s : Signal M V) :
    ∃ z, 2*d.L≤z ∧ z≤3*d.L ∧
      Chart.Link (D.synthetic T d (window d (w.drop c)) θ s) (D.line T d w)
        (c-d.H) d.H (d.H+d.R) z := by
  have := d.localData
  have full := inp.valid hw
  have short := inp.receiver (her.take (her.drop hw c) (1000*d.L)) time s
  obtain ⟨z,site,low,near⟩ := short.dense (2*d.L)
  have cap : z≤3*d.L := by omega
  refine ⟨z,low,cap,short,full,by omega,site,?_,?_,?_,?_⟩
  · exact fun _ lo hi => Reader.windowSite cut room lo (by omega)
  · exact fun _ lo hi _ => (Reader.windowData cut lo (by omega)).1
  · exact fun _ lo hi _ => (Reader.windowData cut lo (by omega)).2
  exact fun _ _ lo ord hi => Reader.windowProduct cut lo ord (by omega)
end Inputs

namespace Probe
theorem translate (P : Probe V) (cut : d.H≤c) :
    (P.offset d.H).offset (c-d.H)=P.offset c :=
  Probe.ext (by change P.pos+d.H+(c-d.H)=P.pos+c; omega) rfl rfl
end Probe

namespace Chart.Link
variable {C F : Chart d M V} {Q J : Probe V} {h : Claim M V}
  (view : Link C F (c-d.H) d.H (d.H+d.R) z)
include view

theorem offer_window (cut : d.H≤c) (cap : Q.pos≤d.L/2) (room : 2*d.L≤z) :
    C.offered d.H h (Q.offset d.H) ↔ F.offered c h (Q.offset c) := by
  have := d.localData
  rw [view.offered (by unfold Scale.lead; omega) (by omega) (by change Q.pos+d.H≤z; omega),
    Probe.translate _ cut,Nat.add_sub_of_le cut]

theorem resolve_window (cut : d.H≤c) (pos : J.pos≤c) (lo : d.R≤Q.pos)
    (cap : Q.pos≤d.L/2) (room : 2*d.L≤z)
    (common : Common C F (c-d.H) d.H (d.H+d.R) ⟨0,h.seen,h.x⟩ J) :
    C.resolve T ⟨0,h.seen,h.x⟩ h.past (Q.offset d.H) ↔ F.resolve T J h.past (Q.offset c) := by
  have := d.localData
  rw [view.resolve common (by change 0<Q.pos+d.H; omega)
      (by change J.pos<Q.pos+d.H+_; omega) (by change Q.pos+d.H+_≤z; omega),
    Probe.translate _ cut]
end Chart.Link
end
end GSH.Avoider
