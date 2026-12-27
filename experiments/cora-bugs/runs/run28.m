% run28: the quadratic map and the Douglas-Peucker reduction of polygons, the volume of a mirrored polynomial
% zonotope, the density of a probabilistic zonotope of dimension 1.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
p = 'P = polygon([1 2 2 1],[1 1 2 2]) | polygon([10 11 11 10],[1 1 2 2]); ';
% x = (1.5, 1.5), y = (10.5, 1.5): (x1 y1, x2 y2) = (15.75, 2.25)
R('polygon quadMap', [p 'M = quadMap(P,P,{[1 0;0 0];[0 0;0 1]}); out = sprintf(''holds the image: %d'', contains(M,[15.75;2.25]));']);
R('polygon quadMap one', [p 'q = polygon([1 2 2 1],[1 1 2 2]); quadMap(P,q,{[1 0;0 0];[0 0;0 1]}); out = ''no error'';']);
R('polygon compact_', 'P = polygon([0 1 1 0],[0 0 1 1]) | polygon([3 5 5 3],[0 0 2 2]) | polygon([8 9 9 8],[5 5 6 6]); Q = compact(P,''douglasPeucker'',0.5); out = sprintf(''area %.2f, reduced %.2f'', volume(P), volume(Q));');
R('polyZonotope volume_', 'out = sprintf(''volume %g'', volume(polyZonotope([0;0],[0 1;1 0],[],eye(2))));');
R('probZonotope singleGenPlot', 'singleGenPlot(probZonotope([0 0.5],0.3)); out = ''no error'';');
