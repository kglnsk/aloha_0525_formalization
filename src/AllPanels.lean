import Tests00
import Tests01
import Tests02
import Tests03
import Tests04
import Tests05
import Tests06
import Tests07
import Tests08
import Tests09
import Tests10
namespace Aloha.Tests
open Numeric
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem allPanels : gaps.all passes = true := by
  simp only [gaps,rows,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.all_cons,List.all_nil,
    Bool.true_and,
    panel000,panel001,panel002,panel003,panel004,panel005,panel006,panel007,panel008,panel009,
    panel010,panel011,panel012,panel013,panel014,panel015,panel016,panel017,panel018,panel019,
    panel020,panel021,panel022,panel023,panel024,panel025,panel026,panel027,panel028,panel029,
    panel030,panel031,panel032,panel033,panel034,panel035,panel036,panel037,panel038,panel039,
    panel040,panel041,panel042,panel043,panel044,panel045,panel046,panel047,panel048,panel049,
    panel050,panel051,panel052,panel053,panel054,panel055,panel056,panel057,panel058,panel059,
    panel060,panel061,panel062,panel063,panel064,panel065,panel066,panel067,panel068,panel069,
    panel070,panel071,panel072,panel073,panel074,panel075,panel076,panel077,panel078,panel079,
    panel080,panel081,panel082,panel083,panel084,panel085,panel086,panel087,panel088,panel089,
    panel090,panel091,panel092,panel093,panel094,panel095,panel096,panel097,panel098,panel099,
    panel100,panel101,panel102,panel103,panel104,panel105,panel106,panel107,panel108]

theorem passed {g : Panel} (m : g ∈ gaps) : passes g = true :=
  List.all_eq_true.mp allPanels g m

#print axioms passed
end Aloha.Tests
