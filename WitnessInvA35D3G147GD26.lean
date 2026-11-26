import AesSboxSlp

/-!
# WitnessInvA35D3G147GD26: Kernel-Verified Inverse AES S-Box SLP (A=35, AD=3, G=147, GD=26)

Inverse AES S-box (A=35, AD=3, G=147, GD=26, XX=112): new minimum total gate count across the entire 103-file NIST usnistgov/Circuits aes-invsbox/ directory (commit 12030e3) at A<=35/AD=3 (G=147 < 149), strictly dominating aes-invsbox-a35-ad3-g149-gd26 by 2 gates at GD=26.

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 35
- `AND depth (AD)`  = 3
- `#Gates (G)`      = 147 (35 AND + 87 XOR + 25 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 26
- `256/256` exact agreement with FIPS-197 (`aesInvSboxLut` and algebraic `GF(2^8)` `aesInvSboxAlg`).
-/

namespace WitnessInvA35D3G147GD26

open AesSboxMc AesSboxSlp

def aesInvSbox_a35_ad3_g147_gd26 : SlpCircuit where
  gates := [
    ⟨.xnor,   1,   2⟩, -- w8: t1
    ⟨.xnor,   0,   7⟩, -- w9: t2
    ⟨.xor ,   3,   5⟩, -- w10: t3
    ⟨.xnor,   5,   6⟩, -- w11: t4
    ⟨.xnor,   9,   1⟩, -- w12: t5
    ⟨.xor ,  10,   2⟩, -- w13: t6
    ⟨.xnor,   3,   7⟩, -- w14: t7
    ⟨.xor ,  13,  12⟩, -- w15: t8
    ⟨.xor ,  14,   6⟩, -- w16: t9
    ⟨.xor ,  12,   5⟩, -- w17: t10
    ⟨.xor ,   4,   5⟩, -- w18: t11
    ⟨.xnor,  14,  13⟩, -- w19: t12
    ⟨.xor ,  16,   9⟩, -- w20: t13
    ⟨.xor ,  20,  19⟩, -- w21: t14
    ⟨.xor ,  19,  18⟩, -- w22: t15
    ⟨.xnor,  22,  15⟩, -- w23: t16
    ⟨.xor ,  23,  16⟩, -- w24: t17
    ⟨.xnor,   9,   8⟩, -- w25: t18
    ⟨.xor ,  24,  13⟩, -- w26: t19
    ⟨.xor ,   2,   3⟩, -- w27: t20
    ⟨.xor ,  21,   4⟩, -- w28: t21
    ⟨.xnor,  11,   8⟩, -- w29: t22
    ⟨.xor ,  26,  25⟩, -- w30: t23
    ⟨.and ,  12,   9⟩, -- w31: a1
    ⟨.and ,   8,  11⟩, -- w32: a2
    ⟨.and ,  14,  29⟩, -- w33: a3
    ⟨.and ,  16,  25⟩, -- w34: a4
    ⟨.and ,  10,  27⟩, -- w35: a5
    ⟨.and ,  22,  11⟩, -- w36: a6
    ⟨.and ,  22,  14⟩, -- w37: a7
    ⟨.xor ,  32,  37⟩, -- w38: t24
    ⟨.and ,  21,  17⟩, -- w39: a8
    ⟨.and ,  19,  28⟩, -- w40: a9
    ⟨.xor ,  35,  34⟩, -- w41: t25
    ⟨.xor ,  34,  36⟩, -- w42: t26
    ⟨.and ,  26,  23⟩, -- w43: a10
    ⟨.and ,  30,  13⟩, -- w44: a11
    ⟨.xor ,  42,  43⟩, -- w45: t27
    ⟨.xor ,  33,  45⟩, -- w46: t28
    ⟨.xor ,  38,  45⟩, -- w47: t29
    ⟨.xor ,   1,  46⟩, -- w48: t30
    ⟨.xor ,  31,  43⟩, -- w49: t31
    ⟨.xor ,  24,  35⟩, -- w50: t32
    ⟨.xor ,  50,  40⟩, -- w51: t33
    ⟨.xor ,  51,  31⟩, -- w52: t34
    ⟨.xor ,  39,  52⟩, -- w53: t35
    ⟨.xor ,  53,  29⟩, -- w54: t36
    ⟨.xor ,  47,  51⟩, -- w55: t37
    ⟨.xor ,  55,  29⟩, -- w56: t38
    ⟨.xor ,  26,  54⟩, -- w57: t39
    ⟨.xor ,  55,  22⟩, -- w58: t40
    ⟨.xor ,  57,  12⟩, -- w59: t41
    ⟨.xnor,  58,  28⟩, -- w60: t42
    ⟨.xnor,  56,  49⟩, -- w61: t43
    ⟨.xnor,  60,  24⟩, -- w62: t44
    ⟨.xnor,  20,  53⟩, -- w63: t45
    ⟨.xnor,  55,  27⟩, -- w64: t46
    ⟨.xor ,  57,  11⟩, -- w65: t47
    ⟨.xor ,  56,  25⟩, -- w66: t48
    ⟨.xnor,  56,  15⟩, -- w67: t49
    ⟨.xor ,  59,  14⟩, -- w68: t50
    ⟨.xor ,  61,  44⟩, -- w69: t51
    ⟨.xnor,  62,  18⟩, -- w70: t52
    ⟨.and ,  58,  53⟩, -- w71: a12
    ⟨.and ,  54,  56⟩, -- w72: a13
    ⟨.xor ,  37,  72⟩, -- w73: t53
    ⟨.and ,  62,  63⟩, -- w74: a14
    ⟨.and ,  66,  57⟩, -- w75: a15
    ⟨.and ,  65,  60⟩, -- w76: a16
    ⟨.xor ,  75,  74⟩, -- w77: t54
    ⟨.xor ,  46,  61⟩, -- w78: t55
    ⟨.xor ,  57,  55⟩, -- w79: t56
    ⟨.xnor,  79,  70⟩, -- w80: t57
    ⟨.xor ,  79,  15⟩, -- w81: t58
    ⟨.xnor,  62,  48⟩, -- w82: t59
    ⟨.xnor,  80,  24⟩, -- w83: t60
    ⟨.xor ,  81,  11⟩, -- w84: t61
    ⟨.and ,  70,  82⟩, -- w85: a17
    ⟨.and ,  59,  81⟩, -- w86: a18
    ⟨.xor ,  74,  86⟩, -- w87: t62
    ⟨.xor ,  72,  86⟩, -- w88: t63
    ⟨.xnor,  84,  13⟩, -- w89: t64
    ⟨.xnor,  80,  41⟩, -- w90: t65
    ⟨.and ,  64,  89⟩, -- w91: a19
    ⟨.and ,  84,  68⟩, -- w92: a20
    ⟨.xor ,  75,  92⟩, -- w93: t66
    ⟨.xor ,  32,  93⟩, -- w94: t67
    ⟨.xor ,  71,  94⟩, -- w95: t68
    ⟨.xor ,  73,  95⟩, -- w96: t69
    ⟨.xor ,  87,  69⟩, -- w97: t70
    ⟨.and ,  67,  83⟩, -- w98: a21
    ⟨.xnor,  69,  89⟩, -- w99: t71
    ⟨.xor ,  69,  94⟩, -- w100: t72
    ⟨.xor ,  52,  99⟩, -- w101: t73
    ⟨.and ,  79, 101⟩, -- w102: a22
    ⟨.xor ,  97,  95⟩, -- w103: t74
    ⟨.xor , 103,  91⟩, -- w104: t75
    ⟨.xor , 104, 100⟩, -- w105: t76
    ⟨.xor ,  90,  97⟩, -- w106: t77
    ⟨.xnor, 101,  82⟩, -- w107: t78
    ⟨.and , 107,  80⟩, -- w108: a23
    ⟨.xor ,  88,  78⟩, -- w109: t79
    ⟨.xor ,  93, 106⟩, -- w110: t80
    ⟨.xnor, 102, 108⟩, -- w111: t81
    ⟨.xor ,  98, 106⟩, -- w112: t82
    ⟨.and , 100, 111⟩, -- w113: a24
    ⟨.and , 111, 110⟩, -- w114: a25
    ⟨.xor ,  85, 101⟩, -- w115: t83
    ⟨.xor , 115, 108⟩, -- w116: t84
    ⟨.xnor, 115, 102⟩, -- w117: t85
    ⟨.and , 116,  96⟩, -- w118: a26
    ⟨.and , 104, 116⟩, -- w119: a27
    ⟨.and , 105, 117⟩, -- w120: a28
    ⟨.and , 117, 109⟩, -- w121: a29
    ⟨.xor ,  76, 112⟩, -- w122: t86
    ⟨.xor , 103, 112⟩, -- w123: t87
    ⟨.xor , 122,  77⟩, -- w124: t88
    ⟨.xor , 123, 110⟩, -- w125: t89
    ⟨.xor , 122,  78⟩, -- w126: t90
    ⟨.xor , 122,  88⟩, -- w127: t91
    ⟨.xor , 124,  96⟩, -- w128: t92
    ⟨.and , 128, 111⟩, -- w129: a30
    ⟨.and , 127, 111⟩, -- w130: a31
    ⟨.and , 117, 124⟩, -- w131: a32
    ⟨.and , 116, 126⟩, -- w132: a33
    ⟨.and , 116, 123⟩, -- w133: a34
    ⟨.and , 125, 117⟩, -- w134: a35
    ⟨.xor , 130, 132⟩, -- w135: t93
    ⟨.xor , 118, 131⟩, -- w136: t94
    ⟨.xor , 114, 134⟩, -- w137: t95
    ⟨.xor , 121, 136⟩, -- w138: t96
    ⟨.xor , 137, 138⟩, -- w139: t97
    ⟨.xor , 139, 130⟩, -- w140: y7
    ⟨.xor , 136, 135⟩, -- w141: y4
    ⟨.xor , 133, 134⟩, -- w142: t98
    ⟨.xor , 118, 129⟩, -- w143: t99
    ⟨.xor , 113, 120⟩, -- w144: t100
    ⟨.xor , 144, 143⟩, -- w145: t101
    ⟨.xor , 113, 119⟩, -- w146: t102
    ⟨.xor , 146, 142⟩, -- w147: t103
    ⟨.xor , 147, 145⟩, -- w148: y6
    ⟨.xor , 137, 143⟩, -- w149: y5
    ⟨.xor , 147, 149⟩, -- w150: y0
    ⟨.xor , 132, 144⟩, -- w151: t104
    ⟨.xor , 151, 139⟩, -- w152: y1
    ⟨.xor , 135, 149⟩, -- w153: y2
    ⟨.xor , 145, 142⟩ -- w154: y3
  ]
  outs := [150, 152, 153, 154, 141, 149, 148, 140]

theorem aesInvSbox_a35_ad3_g147_gd26_cert :
    IsAesInvSboxSlp aesInvSbox_a35_ad3_g147_gd26 35 3 147 26 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesInvSboxLut_of_evalAll256 aesInvSbox_a35_ad3_g147_gd26 (by decide +kernel)⟩

theorem aesInvSbox_a35_ad3_g147_gd26_cert_alg :
    ∀ x : BitVec 8, aesInvSbox_a35_ad3_g147_gd26.eval x = aesInvSboxAlg x :=
  aesInvSbox_a35_ad3_g147_gd26_cert.eq_alg

#print axioms aesInvSbox_a35_ad3_g147_gd26_cert

end WitnessInvA35D3G147GD26
