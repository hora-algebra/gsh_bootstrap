module

public import GSH.Mixed.Geom.Receiver

@[expose] public section

/-!
A probe and a default successor are addressable by the visible
suffix on an angular agreement. Pure interval translation uses
every selected signal, including those with no associated site.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n t u : Nat} {P : Tiling s} {o o' : Int}

variable {j : Int} {p q m v J H K : Nat}

namespace Timeline
variable (A)

theorem no_signal (pure : GSH.Sites.Low s A.observed m n)
    (beginAt : m ≤ z+40*s.g) (endAt : z+60*s.g ≤ n) : ¬ A.chart.signal z :=
  fun h => A.signals.select z h (pure.inside beginAt (by omega))

theorem probe_pure (pure : GSH.Sites.Low s A.observed m n)
    (beginAt : m ≤ p+200*s.R) (endAt : p+J+500*s.R ≤ n) :
    A.line.pick (A.chart.scalar p+J+s.δ+300*s.R) = A.line.probe p := by
  have := A.chart.close p
  have eq : A.line.theta p=A.chart.scalar p+s.δ+300*s.R := rfl
  exact A.ends.same_gap A.signals pure (by omega) (by omega)
    (by omega) (by omega)

theorem receive (old : A.line.site p) (live : p<A.stop)
    (probe : A.line.pick (a+t)=A.line.probe p) (before : a≤A.stop) :
    a+(A.line.suffix a).receiveAt t=A.line.next p := by
  rw [←Line.receive_suffix (P:=A.line) before,Line.receive_next A.metric old live probe]

theorem ordinary_receive (old : A.line.site p) (live : p<A.stop)
    (early : a ≤ A.chart.scalar p+s.R) (before : a≤A.stop) :
    let t := A.chart.scalar p+s.δ+300*s.R-a
    s.δ+200*s.R ≤ t ∧ a+(A.line.suffix a).receiveAt t=A.line.next p := by
  refine ⟨by omega,A.receive old live ?_ before⟩
  unfold Line.probe
  change A.line.pick (a+(A.chart.scalar p+s.δ+300*s.R-a)) =
    A.line.pick (A.chart.scalar p+s.δ+300*s.R)
  rw [Nat.add_sub_of_le (by omega)]

theorem shifted_receive (old : A.line.site p) (live : p<A.stop)
    (pure : GSH.Sites.Low s A.observed m n)
    (beginAt : m ≤ p+200*s.R) (endAt : p+J+500*s.R ≤ n)
    (early : a ≤ A.chart.scalar p+J+s.R) (before : a≤A.stop) :
    let t := A.chart.scalar p+J+s.δ+300*s.R-a
    s.δ+200*s.R ≤ t ∧ a+(A.line.suffix a).receiveAt t=A.line.next p := by
  refine ⟨by omega,A.receive old live ?_ before⟩
  rw [Nat.add_sub_of_le (by omega),A.probe_pure pure beginAt endAt]

variable {A}

theorem Tiled.window (_h : A.Tiled P o) (pure : GSH.Sites.Low s A.observed m n)
    (eq : (J:Int)=j*P.program.S)
    (onset : m ≤ p+4*H) (delay : (5:Int)*H ≤ P.program.delay)
    (inside : p+K+5*H+J+61*s.g ≤ n) :
    ∀ x : Int, (p:Int)-H ≤ x → x ≤ p+K+5*H →
      P.grid o A.marks (x+J) = (P.grid o A.marks x).move J := by
  rw [eq]
  apply P.program.window o (by omega)
  intro y mem early late
  obtain ⟨z,rfl,signal⟩ := A.natural mem
  have := P.short
  exact A.no_signal pure (by omega) (by omega) signal

theorem Tiled.move (h : A.Tiled P o) (pure : GSH.Sites.Low s A.observed m n)
    (eq : (J:Int)=j*P.program.S)
    (onset : m ≤ p+4*H) (delay : (5:Int)*H ≤ P.program.delay)
    (inside : p+K+5*H+J+61*s.g ≤ n)
    (lo : p≤x+H) (hi : x≤p+K+5*H) :
    A.chart.scalar (x+J)=A.chart.scalar x+J := by
  have e := h.window pure eq onset delay inside x (by omega) (by omega)
  have z := GSH.Mix.Tiles.anchor_move P.D (P.N*P.D) e
  rw [←Int.natCast_add,←h.anchor,←h.anchor] at z
  omega

end Timeline

namespace Shield

theorem receive (h : Shield A B a b) (pa : A.Tiled P o) (pb : B.Tiled P o')
    (rel : o'=o+((b:Int)-a)) (late : s.δ+200*s.R ≤ t)
    (old : A.line.site p)
    (selected : a+(A.line.suffix a).receiveAt t=A.line.next p)
    (correct : (A.line.suffix a).pick t < (A.line.suffix a).bound →
      (A.line.suffix a).post ((A.line.suffix a).pick t) =
      (B.line.suffix b).post ((A.line.suffix a).pick t)) :
    a+(B.line.suffix b).receiveAt t=A.line.next p ∧ p<A.line.next p ∧
      (A.line.next p<A.stop →
        A.cost p+5*s.δ ≤ A.cost (A.line.next p) ∧ A.cost (A.line.next p) ≤ A.cost p+100*s.δ) := by
  rw [←(h.right_list pa pb rel late).receive correct]
  exact ⟨selected,A.ahead p,fun hit => A.cost_step old (by omega)⟩

end Shield
end
end GSH.Mixed.Geom
