% run24: matrix sets and partition: the sum of a matrix polytope with another class, one entry of a matrix
% zonotope, both plots, the center of the current cell and a partition of an interval.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
v = 'V = cat(3, [0 0;0 0], [1 0;0 0], [0 1;0 0]); ';
R('matPolytope plus', [v 'S = matPolytope(V) + intervalMatrix(10*ones(2), ones(2)); out = sprintf(''vertices unchanged: %d'', isequal(S.V, V));']);
R('matPolytope plot', [v 'plot(matPolytope(V), [1 2]); out = ''no error'';']);
R('matZonotope subsref', 'Z = matZonotope(zeros(2), cat(3, [1 2;3 4], [5 6;7 8])); z = Z(1,2); out = [''generators '' mat2str(z.G(:)'')];');
R('intervalMatrix plot', 'plot(intervalMatrix(zeros(2), ones(2)), [1 2]); out = ''no error'';');
R('partition cellCenter', 'cellCenter(partition([0 1;0 1], [2;2])); out = ''no error'';');
R('partition partition', 'P = partition(interval([0;0],[1;1]), [2;2]); out = [''class '' class(P)]; nrOfCells(P);');
R('partition matrix', 'P = partition([0 1;0 1], [2;2]); out = sprintf(''%d cells'', nrOfCells(P));');
