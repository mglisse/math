// Free lines among unit balls in R³ | GPT-6.3-Astra
// Written by render.py from model.py. Camera coordinates, unit radii.
#version 3.7;
global_settings { assumed_gamma 1 }
background { color rgb 1 }
camera {
  perspective
  location <0,0,0>
  right x*35.594726636815594
  up y*6.3451189157837335
  direction <3.150538300230,0.295048106610,49.000000000000>
}

light_source {
  <-442.233402880594,414.063488203356,-186.544146846233> color rgb <0.880000000000,0.860000000000,0.830000000000>
  parallel point_at <0,0,49> area_light <560,0,0>,<0,560,0>,33,33 adaptive 1 circular orient
}
light_source {
  <482.417830949289,139.365151163128,-363.735255367725> color rgb <0.300000000000,0.340000000000,0.410000000000>
  parallel point_at <0,0,49> shadowless
}
light_source {
  <205.161614380546,447.625340466646,473.311520650674> color rgb <0.840000000000,0.930000000000,1.080000000000>
  parallel point_at <0,0,49> shadowless
}
light_source {
  <-282.739032391784,-578.329838983194,138.962419397386> color rgb <0.210000000000,0.240000000000,0.280000000000>
  parallel point_at <0,0,49> shadowless
}
light_source {
  <-418.073914921595,133.783652774910,-430.391422443428> color rgb <0.320000000000,0.330000000000,0.360000000000>
  parallel point_at <0,0,49> shadowless
}
light_source {
  <459.619407771256,-367.695526217005,324.771644662753> color rgb <0.220000000000,0.190000000000,0.160000000000>
  parallel point_at <0,0,49> shadowless
}
#declare Shade = function(x,y,z) {
  1.000000000000/pow(pow(x-(-14.927742160419),2)+pow(y-(0.080932641534),2)+pow(z-(56.099187552078),2),1.5) +
  1.000000000000/pow(pow(x-(-12.170012159792),2)+pow(y-(-0.063593863661),2)+pow(z-(54.926994166610),2),1.5) +
  1.000000000000/pow(pow(x-(-9.412282159164),2)+pow(y-(-0.208120368856),2)+pow(z-(53.754800781142),2),1.5) +
  1.000000000000/pow(pow(x-(-6.654552158537),2)+pow(y-(-0.352646874052),2)+pow(z-(52.582607395674),2),1.5) +
  2.998000000000/pow(pow(x-(-4.167924074142),2)+pow(y-(1.286852733042),2)+pow(z-(50.552650300502),2),1.5) +
  2.980318584071/pow(pow(x-(-1.505812339724),2)+pow(y-(1.007809864522),2)+pow(z-(49.172088411613),2),1.5) +
  2.927587281698/pow(pow(x-(3.920520018020),2)+pow(y-(0.555045627992),2)+pow(z-(46.638202733949),2),1.5) +
  2.840739390268/pow(pow(x-(6.597190478251),2)+pow(y-(0.220510577670),2)+pow(z-(45.298734001396),2),1.5) +
  2.721312040604/pow(pow(x-(12.041093724355),2)+pow(y-(-0.281485313735),2)+pow(z-(42.812256068630),2),1.5) +
  2.571418991106/pow(pow(x-(14.738036246317),2)+pow(y-(-0.658120135286),2)+pow(z-(41.525670594409),2),1.5)
}
plane {
  <-0.135686644761,0.892905962107,-0.429311166018>, -22.98634713489413
  texture {
    pigment {
      function { min(1,max(0,Shade(x,y,z)-.07)) }
      color_map { [0 rgb 1] [1 rgb <.48,.54,.60>] }
    }
    finish { ambient rgb <0.725693041333,0.718562828726,0.703913388374> diffuse 0.235 }
  }
}
// B0
sphere {
  <-14.927742160419,0.080932641534,56.099187552078>, 1
  texture {
    pigment { color srgb <0.219607843137,0.498039215686,0.752941176471> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// B1
sphere {
  <-12.170012159792,-0.063593863661,54.926994166610>, 1
  texture {
    pigment { color srgb <0.219607843137,0.498039215686,0.752941176471> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// B2
sphere {
  <-9.412282159164,-0.208120368856,53.754800781142>, 1
  texture {
    pigment { color srgb <0.219607843137,0.498039215686,0.752941176471> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// B3
sphere {
  <-6.654552158537,-0.352646874052,52.582607395674>, 1
  texture {
    pigment { color srgb <0.219607843137,0.498039215686,0.752941176471> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// A1
sphere {
  <-4.167924074142,1.286852733042,50.552650300502>, 1
  texture {
    pigment { color srgb <0.243137254902,0.623529411765,0.572549019608> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// A2
sphere {
  <-1.505812339724,1.007809864522,49.172088411613>, 1
  texture {
    pigment { color srgb <0.243137254902,0.623529411765,0.572549019608> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// A3
sphere {
  <3.920520018020,0.555045627992,46.638202733949>, 1
  texture {
    pigment { color srgb <0.243137254902,0.623529411765,0.572549019608> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// A4
sphere {
  <6.597190478251,0.220510577670,45.298734001396>, 1
  texture {
    pigment { color srgb <0.243137254902,0.623529411765,0.572549019608> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// A5
sphere {
  <12.041093724355,-0.281485313735,42.812256068630>, 1
  texture {
    pigment { color srgb <0.243137254902,0.623529411765,0.572549019608> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
// A6
sphere {
  <14.738036246317,-0.658120135286,41.525670594409>, 1
  texture {
    pigment { color srgb <0.243137254902,0.623529411765,0.572549019608> }
    finish { ambient .205 diffuse .68 brilliance 1.12 specular .225 roughness .065 }
  }
}
