import StrongColoring.Proof.DeficiencyOne
import StrongColoring.Proof.ExcessReduction

/-!
# Strong four-colouring with at most twelve triangle components

This is a bounded case of P. Haxell's Problem 3.1 in A. Onderko (ed.),
*Open problems of the 33rd Workshop on Cycles and Colourings* (2025),
arXiv:2511.02892. The underlying statement follows the Formal Conjectures
authors' `FormalConjectures/Arxiv/2511.02892/StrongColouring.lean`.

The Hall branch applies without a bound on the number of triangles. In
the remaining branch, a family with deficit at least two leaves at most
four slots for long-cycle excess and outside ports together. The local
terminal result is applied only to those long cycles. Induction on the
number of cycles takes care of the outside.

## References

* N. Alon (1988), doi:10.1007/BF02783300, and M. R. Fellows (1990),
  doi:10.1137/0403018, on the strong chromatic number.
* H. Fleischner and M. Stiebitz (FleischnerStiebitz1992),
  doi:10.1016/0012-365X(92)90588-7, on cycles and triangles.
* P. E. Haxell (2004), doi:10.1017/S0963548304006157, on strong colouring.
* J. McDonald and G. J. Puleo (McDonaldPuleo2022), *Strong coloring
  2-regular graphs: Cycle restrictions and partial colorings*, J. Graph
  Theory (2022), doi:10.1002/jgt.22800, arXiv:2001.05051.
* A. Dalal, J. McDonald and S. Shan (2026), doi:10.1016/j.disc.2025.114696,
  arXiv:2406.17723, on the related three-colouring reduction.
* L.-D. Öhman, path-extension problem, Section 5.
-/

namespace Proof

theorem TheoremDTwelve : Spec.TheoremDTwelve :=
  Conditional.assemblyTheoremDTwelve TheoremDDeficiencyLeOne ExcessReduction.ExcessReductionStep

end Proof
